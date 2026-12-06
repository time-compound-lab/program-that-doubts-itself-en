-- Chapter 3, 3.4: definitions the kernel refuses
inductive Bad where
  | mk : (Bad → False) → Bad
