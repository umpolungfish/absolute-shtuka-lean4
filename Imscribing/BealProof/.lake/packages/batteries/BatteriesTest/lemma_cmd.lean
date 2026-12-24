import Batteries.Tactic.Lemma

-- lemma disabled by default
/--
info: Try this:
  [apply] theorem
---
error: `lemma` is not supported by default, please use `theorem` instead.
Use `set_option lang.lemmaCmd true` to enable the use of the `lemma` command in a file.
Use the command line option `-Dlang.lemmaCmd=true` to enable the use of `lemma` globally.
-/
#guard_msgs in
lemma test1 : 3 < 7 := by decide
#print axioms test1

-- lemma enabled for one command
set_option lang.lemmaCmd true in
lemma test2 : 3 < 7 := by decide
#print axioms test2

-- lemma disabled again
/--
info: Try this:
  [apply] theorem
---
error: `lemma` is not supported by default, please use `theorem` instead.
Use `set_option lang.lemmaCmd true` to enable the use of the `lemma` command in a file.
Use the command line option `-Dlang.lemmaCmd=true` to enable the use of `lemma` globally.
-/
#guard_msgs in
lemma test3 : 3 < 7 := by decide
#print axioms test3

-- lemma enabled for rest of file
set_option lang.lemmaCmd true

lemma test4 : 3 < 7 := by decide
#print axioms test4

lemma test5 : 3 < 7 := by decide
#print axioms test5

#print axioms test1
#print axioms test2
#print axioms test3
#print axioms test4
#print axioms test5
