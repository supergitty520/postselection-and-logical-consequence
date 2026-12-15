import Std

/-!
Four paths. The two coordinates (x,y) denote x + ω y, ω² + ω + 1 = 0.
All scalar arguments are symbolic in an arbitrary linearly ordered field.
No probability or physical claim is imported as an axiom.
-/
open Std Lean.Grind

namespace FourPaths

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Squared modulus in the real basis (1,ω). -/
def normSq (x y : R) := x*x - x*y + y*y

private theorem self_mul (z : R) : 0 ≤ z*z := by
  rw [OrderedRing.mul_nonneg_iff]
  grind

theorem normSq_nonneg (x y : R) : 0 ≤ normSq x y := by
  have hx : 0 ≤ (2*x-y)*(2*x-y) := self_mul _
  have hy : 0 ≤ y*y := self_mul _
  unfold normSq
  grind

/-- Joint success weight for a directly projected block, containing x
paths from the first pair and y from the second. No conditional division. -/
def joint (t x y : R) := ((1-t)*(x+y) + t * normSq x y) / 16

def binary (t x y : R) := joint t x y + joint t (2-x) (2-y)

def A (t : R) := binary t 2 0
def B (t : R) := binary t 1 1
def C (t : R) := binary t 1 1
def witness (t : R) := A t - B t - C t

theorem rates (t : R) :
    A t = (1+t)/4 ∧ B t = (2-t)/8 ∧ C t = (2-t)/8 := by
  unfold A B C binary joint normSq
  grind

theorem witness_formula (t : R) : witness t = (2*t-1)/4 := by
  obtain ⟨ha,hb,hc⟩ := rates t
  unfold witness
  rw [ha,hb,hc]
  grind

theorem threshold (t : R) : witness t ≤ 0 ↔ t ≤ 1/2 := by
  rw [witness_formula]
  grind

theorem positive_iff (t : R) : 0 < witness t ↔ 1/2 < t := by
  rw [witness_formula]
  grind

theorem all_binary (t x y : R) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hx : x = 0 ∨ x = 1 ∨ x = 2) (hy : y = 0 ∨ y = 1 ∨ y = 2) :
    0 < binary t x y ∧
    4 * joint t x y = (x+y) * binary t x y := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    unfold binary joint normSq <;> grind

theorem selected_probability (t x y : R) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hx : x = 0 ∨ x = 1 ∨ x = 2) (hy : y = 0 ∨ y = 1 ∨ y = 2) :
    joint t x y / binary t x y = (x+y)/4 := by
  obtain ⟨hpos,heq⟩ := all_binary t x y ht hu hx hy
  have nz : binary t x y ≠ 0 := by grind
  have hc := Field.mul_inv_cancel nz
  rw [Field.div_eq_mul_inv]
  grind

theorem compare_three (t : R) (ht : 0 ≤ t) :
    let z := joint t 2 0 + 2 * joint t 0 1
    0 < z ∧ joint t 2 0 / z = (1+t)/(2+t) := by
  dsimp only
  have hz : joint t 2 0 + 2 * joint t 0 1 = (2+t)/8 := by
    unfold joint normSq
    grind
  rw [hz]
  have hj : joint t 2 0 = (1+t)/8 := by unfold joint normSq; grind
  rw [hj]
  have n1 : (2+t)/8 ≠ 0 := by grind
  have n2 : 2+t ≠ 0 := by grind
  have h1 := Field.mul_inv_cancel n1
  have h2 := Field.mul_inv_cancel n2
  constructor
  · grind
  · rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv (1+t) (2+t)]
    grind

theorem endpoints :
    witness (0 : R) = -(1/4) ∧ witness (1/2 : R) = 0 ∧
    witness (1 : R) = 1/4 ∧
    joint (1 : R) 2 0 / (joint 1 2 0 + 2 * joint 1 0 1) = 2/3 := by
  have h := (compare_three (1 : R) (by grind)).2
  rw [witness_formula, witness_formula, witness_formula, h]
  grind

/-- Three observed rates, each within e of the corresponding true rate. -/
theorem rate_error (a b c a' b' c' e : R)
    (ha : -e ≤ a' - a ∧ a' - a ≤ e)
    (hb : -e ≤ b' - b ∧ b' - b ≤ e)
    (hc : -e ≤ c' - c ∧ c' - c ≤ e) :
    -3*e ≤ a'-b'-c' - (a-b-c) ∧ a'-b'-c' - (a-b-c) ≤ 3*e := by
  grind

theorem exact_gap :
    joint (1 : R) 2 0 / (joint 1 2 0 + 2 * joint 1 0 1) -
    joint 1 2 0 / binary 1 2 0 = 1/6 := by
  have h := (endpoints (R := R)).2.2.2
  have k := selected_probability (1 : R) 2 0 (by grind) (by grind)
    (by grind) (by grind)
  rw [h,k]
  grind

#print axioms normSq_nonneg
#print axioms witness_formula
#print axioms threshold
#print axioms positive_iff
#print axioms all_binary
#print axioms selected_probability
#print axioms compare_three
#print axioms endpoints
#print axioms exact_gap
#print axioms rate_error
end FourPaths
