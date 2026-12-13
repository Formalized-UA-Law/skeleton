import Skeleton.Basic
import Skeleton.Generated

open Skeleton.Generated

/-
`lake build` elaborates every theorem.
These commands record the axioms of one theorem of each kind.
`tools/verify.py` prints the axioms of every theorem.
-/

#print axioms constitution_nodup
#print axioms civil_nodup
#print axioms civil_refs_constitution_0
#print axioms administrativeOffenses_dup_1630000
#print axioms administrativeOffenses_nodup_rest
#print axioms administrativeOffenses_nondecreasing
