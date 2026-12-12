/-
The types of the normative skeleton.

An article number is the official label, up to three segments: `96-10-1` is
`{ a := 96, b := 10, c := 1 }`. A missing segment is zero. The code
`a * 10000 + b * 100 + c` is unique while `b` and `c` stay below 100,
which `codeFits` checks for every embedded article.
-/
namespace Skeleton

structure ArticleKey where
  a : Nat
  b : Nat := 0
  c : Nat := 0
deriving DecidableEq, Repr, BEq, Inhabited

def ArticleKey.code (k : ArticleKey) : Nat :=
  k.a * 10000 + k.b * 100 + k.c

structure Article where
  key : ArticleKey
  parts : Nat
  items : Nat
  excluded : Bool
  texture : Nat
deriving Repr

def Article.code (article : Article) : Nat :=
  article.key.code

def codeFits (key : ArticleKey) : Bool :=
  decide (key.b < 100) && decide (key.c < 100)

/-- Strict increase. A `true` result is proved equivalent to `List.Nodup`. -/
def increasing : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && increasing (b :: rest)

def nondecreasing : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && nondecreasing (b :: rest)

/-- `gaps` lists every missing major number from 1 through the largest major. -/
def gapsExact (codes gaps : List Nat) : Bool :=
  let absent := gaps.all fun g => codes.all fun n => decide (n / 10000 ≠ g)
  let maxA := codes.foldl (fun m n => Nat.max m (n / 10000)) 0
  let complete := (List.range (maxA + 1)).all fun g =>
    decide (g = 0) || codes.any (fun n => decide (n / 10000 = g)) || gaps.contains g
  absent && complete

private theorem increasing_step {a b : Nat} {rest : List Nat} :
    increasing (a :: b :: rest) = (decide (a < b) && increasing (b :: rest)) := by
  rfl

private theorem mem_gt_of_increasing {a x : Nat} {xs : List Nat}
    (h : increasing (a :: xs) = true) (hx : x ∈ xs) : a < x := by
  induction xs generalizing a with
  | nil => cases hx
  | cons b rest ih =>
    rw [increasing_step] at h
    have split := Bool.and_eq_true_iff.mp h
    have hlt : a < b := of_decide_eq_true split.1
    cases hx with
    | head => exact hlt
    | tail _ hmem => exact Nat.lt_trans hlt (ih split.2 hmem)

theorem increasing_nodup : ∀ xs, increasing xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_nil⟩
    intro hin
    cases hin
  | a :: b :: rest, h => by
    rw [increasing_step] at h
    have split := Bool.and_eq_true_iff.mp h
    have restNodup := increasing_nodup (b :: rest) split.2
    refine List.nodup_cons.mpr ⟨?_, restNodup⟩
    intro hin
    have hform : increasing (a :: b :: rest) = true := by
      rw [increasing_step]
      exact h
    exact Nat.lt_irrefl a (mem_gt_of_increasing hform hin)

end Skeleton
