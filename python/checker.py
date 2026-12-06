# Chapter 16: a small external checker that reads
# Lean's export (NDJSON)
# usage: python3 checker.py export.ndjson
import json
import sys
from itertools import product

# ---- 1. read names, levels, and terms ----
names = {0: ""}        # name number → string
levels = {0: ("zero",)}  # level number → level
exprs = {}             # term number → term
decls = []             # list of declarations

def read(path):
    for line in open(path, encoding="utf-8"):
        d = json.loads(line)
        if "in" in d:
            read_name(d)
        elif "il" in d:
            read_level(d)
        elif "ie" in d:
            read_expr(d)
        elif "meta" not in d:
            decls.append(d)

def read_name(d):
    if "str" in d:
        p, s = d["str"]["pre"], d["str"]["str"]
    else:
        p, s = d["num"]["pre"], str(d["num"]["i"])
    pre = names[p]
    names[d["in"]] = pre + "." + s if pre else s

def read_level(d):
    i = d["il"]
    if "succ" in d:
        levels[i] = ("succ", levels[d["succ"]])
    elif "max" in d:
        a, b = d["max"]
        levels[i] = ("max", levels[a], levels[b])
    elif "imax" in d:
        a, b = d["imax"]
        levels[i] = ("imax", levels[a], levels[b])
    else:
        levels[i] = ("param", names[d["param"]])

def read_expr(d):
    i = d["ie"]
    if "bvar" in d:
        e = ("bvar", d["bvar"])
    elif "sort" in d:
        e = ("sort", levels[d["sort"]])
    elif "const" in d:
        c = d["const"]
        e = ("const", names[c["name"]],
             tuple(levels[u] for u in c["us"]))
    elif "app" in d:
        a = d["app"]
        e = ("app", exprs[a["fn"]], exprs[a["arg"]])
    elif "lam" in d or "forallE" in d:
        k = "lam" if "lam" in d else "pi"
        b = d.get("lam") or d["forallE"]
        e = (k, exprs[b["type"]], exprs[b["body"]])
    else:
        raise ValueError(f"unsupported term: {d}")
    exprs[i] = e

# ---- 2. environment: types and values ----
env = {}   # name → (level params, type, value/None)
rules = {}  # recursor name → info

def lps(xs):
    return [names[x] for x in xs]

def load_env():
    for d in decls:
        if "inductive" in d:
            ind = d["inductive"]
            for t in ind["types"] + ind["ctors"]:
                env[names[t["name"]]] = (
                    lps(t["levelParams"]),
                    exprs[t["type"]], None)
            for r in ind["recs"]:
                n = names[r["name"]]
                env[n] = (lps(r["levelParams"]),
                          exprs[r["type"]], None)
                rules[n] = r
        else:
            k = next(iter(d))  # def, thm, axiom, etc.
            v = d[k]
            val = v.get("value")
            env[names[v["name"]]] = (
                lps(v["levelParams"]),
                exprs[v["type"]],
                None if val is None else exprs[val])

# ---- 3. computing levels ----
def level_value(l, s):
    """the value with numbers s for level params"""
    k = l[0]
    if k == "zero":
        return 0
    if k == "succ":
        return level_value(l[1], s) + 1
    if k == "max":
        return max(level_value(l[1], s),
                   level_value(l[2], s))
    if k == "imax":
        b = level_value(l[2], s)
        return 0 if b == 0 else max(
            level_value(l[1], s), b)
    return s[l[1]]

def params_of(l, acc):
    if l[0] == "param":
        acc.add(l[1])
    for x in l[1:]:
        if isinstance(x, tuple):
            params_of(x, acc)
    return acc

def level_eq(a, b):
    """equal for every choice of 0 to 2 for params?
    (real checkers normalize and compare)"""
    ps = sorted(params_of(b, params_of(a, set())))
    for vs in product(range(3), repeat=len(ps)):
        s = dict(zip(ps, vs))
        if level_value(a, s) != level_value(b, s):
            return False
    return True

def subst_level(l, s):
    if l[0] == "param":
        return s.get(l[1], l)
    return (l[0],) + tuple(
        subst_level(x, s) if isinstance(x, tuple)
        else x for x in l[1:])

def inst_levels(e, s):
    k = e[0]
    if k == "sort":
        return ("sort", subst_level(e[1], s))
    if k == "const":
        us = tuple(subst_level(u, s) for u in e[2])
        return ("const", e[1], us)
    if k in ("app", "lam", "pi"):
        return (k, inst_levels(e[1], s),
                inst_levels(e[2], s))
    return e

# ---- 4. substituting bound variables ----
def instantiate(e, v, depth=0):
    """replace bvar depth in e with v"""
    k = e[0]
    if k == "bvar":
        return v if e[1] == depth else e
    if k == "app":
        return ("app", instantiate(e[1], v, depth),
                instantiate(e[2], v, depth))
    if k in ("lam", "pi"):
        return (k, instantiate(e[1], v, depth),
                instantiate(e[2], v, depth + 1))
    return e

fresh = [0]
ctx = {}  # free variable → type

def new_fvar(ty):
    fresh[0] += 1
    x = ("fvar", fresh[0])
    ctx[x] = ty
    return x

# ---- 5. computation (β, δ, ι) ----
def spine(e):
    args = []
    while e[0] == "app":
        args.append(e[2])
        e = e[1]
    return e, args[::-1]

def mk_app(f, args):
    for a in args:
        f = ("app", f, a)
    return f

def const_value(c):
    ups, ty, val = env[c[1]]
    return inst_levels(val, dict(zip(ups, c[2])))

def whnf(e):
    while True:
        f, args = spine(e)
        if f[0] == "lam" and args:          # β
            e = mk_app(instantiate(f[2], args[0]),
                       args[1:])
        elif f[0] == "const" and f[1] in rules:
            r = iota(f, args)               # ι
            if r is None:
                return e
            e = r
        elif (f[0] == "const"
              and env[f[1]][2] is not None):
            e = mk_app(const_value(f), args)  # δ
        else:
            return e

def iota(f, args):
    r = rules[f[1]]
    n = (r["numParams"] + r["numMotives"]
         + r["numMinors"])
    major = n + r["numIndices"]
    if len(args) <= major:
        return None
    c, cargs = spine(whnf(args[major]))
    for rule in r["rules"]:
        ctor = names[rule["ctor"]]
        if c[0] == "const" and c[1] == ctor:
            ups = env[f[1]][0]
            rhs = inst_levels(exprs[rule["rhs"]],
                              dict(zip(ups, f[2])))
            nf = rule["nfields"]
            fields = cargs[len(cargs) - nf:]
            return mk_app(rhs, args[:n] + fields
                          + args[major + 1:])
    return None

# ---- 6. deciding equality ----
def is_def_eq(a, b):
    if a == b:
        return True
    a, b = whnf(a), whnf(b)
    if a == b:
        return True
    if a[0] == "sort" and b[0] == "sort":
        return level_eq(a[1], b[1])
    if a[0] == b[0] and a[0] in ("lam", "pi"):
        if not is_def_eq(a[1], b[1]):
            return False
        x = new_fvar(a[1])
        return is_def_eq(instantiate(a[2], x),
                         instantiate(b[2], x))
    if a[0] == "lam" or b[0] == "lam":   # η
        lam, other = ((a, b) if a[0] == "lam"
                      else (b, a))
        x = new_fvar(lam[1])
        return is_def_eq(instantiate(lam[2], x),
                         ("app", other, x))
    fa, xs = spine(a)
    fb, ys = spine(b)
    if (len(xs) == len(ys) and len(xs) > 0
            and is_def_eq(fa, fb)
            and all(map(is_def_eq, xs, ys))):
        return True
    if (fa[0] == fb[0] == "const" and fa[1] == fb[1]
            and len(xs) == len(ys) == 0):
        return all(map(level_eq, fa[2], fb[2]))
    return proof_irrel(a, b)

def proof_irrel(a, b):
    """two proofs of a proposition are equal (Ch.4)"""
    ta = infer(a)
    s = whnf(infer(ta))
    if s[0] != "sort":
        return False
    if not level_eq(s[1], ("zero",)):
        return False
    return is_def_eq(ta, infer(b))

# ---- 7. type inference ----
def infer(e):
    k = e[0]
    if k == "fvar":
        return ctx[e]
    if k == "sort":
        return ("sort", ("succ", e[1]))
    if k == "const":
        ups, ty, _ = env[e[1]]
        return inst_levels(ty, dict(zip(ups, e[2])))
    if k == "app":
        ft = whnf(infer(e[1]))
        if ft[0] != "pi":
            raise TypeError("applying a non-function")
        at = infer(e[2])
        if not is_def_eq(ft[1], at):
            raise TypeError("argument type mismatch")
        return instantiate(ft[2], e[2])
    if k == "lam":
        sort_of(e[1])
        x = new_fvar(e[1])
        body_ty = infer(instantiate(e[2], x))
        return ("pi", e[1], abstract(body_ty, x))
    if k == "pi":
        u = sort_of(e[1])
        x = new_fvar(e[1])
        v = sort_of(instantiate(e[2], x))
        return ("sort", ("imax", u, v))
    raise TypeError(f"cannot type: {k}")

def sort_of(e):
    s = whnf(infer(e))
    if s[0] != "sort":
        raise TypeError("used a non-type as a type")
    return s[1]

def abstract(e, x, depth=0):
    """free variable x in e back to bvar depth"""
    if e == x:
        return ("bvar", depth)
    k = e[0]
    if k == "app":
        return ("app", abstract(e[1], x, depth),
                abstract(e[2], x, depth))
    if k in ("lam", "pi"):
        return (k, abstract(e[1], x, depth),
                abstract(e[2], x, depth + 1))
    return e

# ---- 8. check declarations one at a time ----
def check_all():
    ok = True
    for d in decls:
        k = next(iter(d))
        if k == "inductive":
            continue  # trust inductives (see text)
        v = d[k]
        if "value" not in v:
            print(f"AXIOM {names[v['name']]}")
            continue
        n = names[v["name"]]
        ty, val = exprs[v["type"]], exprs[v["value"]]
        try:
            sort_of(ty)
            if not is_def_eq(infer(val), ty):
                raise TypeError("type/value mismatch")
            print(f"OK    {n}")
        except TypeError as err:
            print(f"NG    {n}: {err}")
            ok = False
    return ok

if __name__ == "__main__":
    read(sys.argv[1])
    load_env()
    sys.exit(0 if check_all() else 1)
