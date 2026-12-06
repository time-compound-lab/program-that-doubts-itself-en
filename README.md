# Code for *The Program That Doubts Itself*

What to Trust Last When AI Writes the Proofs

All the code from *The Program That Doubts Itself* by Cole Ducade (Time & Compound Lab).

## Get the code

- Click the green **Code** button, then **Download ZIP**.
- Or with git: `git clone https://github.com/time-compound-lab/program-that-doubts-itself-en.git`

## Run it

Requirements: Lean 4 v4.35.0 (install with elan; the version is set by lean-toolchain). No Mathlib. The external checker and the set models need Python 3.9 or later (standard library only).

Example:

```
cd Trust
lake build
```

## Layout

`Trust/` is the book's main Lake project. Each chapter is one file: `Trust/Trust/Ch01.lean` is Chapter 1, and so on. If `lake build` succeeds in `Trust`, Lean has accepted the code of every chapter in the main library. To check one chapter, type `lake build Trust.Ch05`. Examples kept out of the main library (the lying tactic in Chapter 7, `Trust/Lie/Skip.lean`; `Trust/Exp/` for Chapter 12; `Trust/Ext/` for Chapter 16) are built by name, e.g. `lake build Trust.Lie.Skip`. `Judge/` is the `lake comparator` project from Chapter 9 (`cheats/` holds the swapped-statement examples). `python/` holds the Python from Chapters 14-16 (`checker.py` is the external checker). `errors/` holds the code the book shows on purpose to produce an error or use a loophole; NN in `ErrNNx.lean` is the chapter number. Check one at a time from inside `Trust`, e.g. `lake env lean ../errors/Err02a.lean`, and you get the same error as in the book.

## License

MIT. Copy it, change it, use it.
