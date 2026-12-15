import ListBudget
import Rigidity
import FourBounds

/-! The two small tests already force all interference to vanish when n ≥ 3, n ≠ 4.
The next module derives the inputs from actual sums on complementary blocks. -/
open Std Lean.Grind
namespace BinaryCore

variable {V R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
attribute [local instance] Lean.Grind.Semiring.natCast

def row (l : List V) (c : V → V → R) (i : V) := (l.map (c i)).sum
def halfSum (l : List V) (c : V → V → R) := (l.map (row l c)).sum / 2

def checks (l : List V) (p : V → R) (c : V → V → R) : Prop :=
  (∀ i, FourBounds.test (p i) 0 (halfSum l c - row l c i)) ∧
  (∀ i j, i ≠ j → FourBounds.test (p i + p j) (c i j)
     (halfSum l c - row l c i - row l c j + c i j))

private theorem cast_gt_two {l : List V} (h : 3 ≤ l.length) :
    (2 : R) < (l.length : R) := by
  have hn : l.length = (l.length-3)+3 := by omega
  have h0 : (0 : R) ≤ ((l.length-3 : Nat) : R) := OrderedRing.natCast_nonneg
  have he : (l.length : R) = ((l.length-3 : Nat) : R)+((3:Nat):R) :=
    (congrArg (fun n : Nat => (n : R)) hn).trans (Semiring.natCast_add _ _)
  have h3 : ((3 : Nat) : R) = 3 := (Semiring.ofNat_eq_natCast 3).symm
  grind

theorem rows_and_balance {l : List V} {p : V → R} {c : V → V → R}
    (hlen : 3 ≤ l.length) (hp : ∀ i, 0 < p i)
    (diag : ∀ i, c i i = 0) (tests : checks l p c) :
    (∀ i, row l c i = 0) ∧ (∀ i j, c i j ≠ 0 → 2*(p i + p j) = 1) := by
  have he : ∀ i, row l c i = halfSum l c := by
    intro i
    obtain ⟨h₁,h₂⟩ := tests.1 i
    have h₃ := hp i
    grind
  have hs := ListBudget.sum_constant (l := l) (f := row l c) (r := halfSum l c)
    (fun i _ => he i)
  have hn := cast_gt_two (R := R) hlen
  have eq : (l.map (row l c)).sum = 2 * halfSum l c := by unfold halfSum; grind
  have hp' : ((l.length : R) - 2) * halfSum l c = 0 := by grind
  have h0 : halfSum l c = 0 := by
    rcases Field.of_mul_eq_zero hp' with h | h
    · grind
    · exact h
  have rows : ∀ i, row l c i = 0 := fun i => (he i).trans h0
  refine ⟨rows, ?_⟩
  intro i j hij
  have hne : i ≠ j := by intro h; subst j; exact hij (diag i)
  obtain ⟨h₁,h₂⟩ := tests.2 i j hne
  rw [h0, rows i, rows j] at h₁ h₂
  grind

theorem rigid {l : List V} {p : V → R} {c : V → V → R}
    (hn : l.Nodup) (hall : ∀ i, i ∈ l)
    (hlen : 3 ≤ l.length) (hex : l.length ≠ 4)
    (hp : ∀ i, 0 < p i) (hs : (l.map p).sum = 1)
    (sym : ∀ i j, c i j = c j i) (diag : ∀ i, c i i = 0)
    (tests : checks l p c) : ∀ i j, c i j = 0 := by
  obtain ⟨rows,bal⟩ := rows_and_balance hlen hp diag tests
  apply Rigidity.rigid l p c hn hall sym diag rows bal
  intro i j k m h₁ h₂ h₃ h₄ h₅ h₆
  by_cases h : 5 ≤ l.length
  · exact ListBudget.four_lt_one hn hp hs h (hall i) (hall j) (hall k) (hall m)
      (by simp [h₁,h₂,h₃,h₄,h₅,h₆])
  · have h3 : l.length = 3 := by omega
    obtain ⟨a,b,d,rfl⟩ : ∃ a b d, l = [a,b,d] := by
      match l with
      | [a,b,d] => exact ⟨a,b,d,rfl⟩
      | [] | [_] | [_,_] | _::_::_::_::_ => simp at h3
    have hi := hall i
    have hj := hall j
    have hk := hall k
    have hm := hall m
    simp only [List.mem_cons,List.not_mem_nil, or_false] at hi hj hk hm
    grind

#print axioms rows_and_balance
#print axioms rigid
end BinaryCore
