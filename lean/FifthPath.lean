import Std

/-!
# A weak fifth path

An unordered binary split is specified by the nonempty subset of paths
1,2,3,4 on the side without path 5.  Scaled weights below are w(B)/W.
The formulas use the real block form of (1-e) G₄ ⊕ [e] directly, with
a and b the counts in the two groups {1,2} and {3,4}.
-/

namespace FifthPath
open Std Lean.Grind
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

open Classical in
noncomputable def mag (x : R) := if 0 ≤ x then x else -x

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem sign_plus {x : R} (h : 0 ≤ x) : mag x = x := if_pos h

private theorem sign_minus {x : R} (h : x ≤ 0) : mag x = -x := by unfold mag; grind

private theorem equal_errors {x y : R} (h : x+y=0) : mag x = mag y := by unfold mag; grind

def fine (e a b : R) := (1-e)*(a+b)/4

def block (e a b : R) := (1-e)*(a^2+b^2-a*b)/4

/-- Expansion of the block form in four path coordinates and a fifth
orthogonal coordinate, including the factor two on off-diagonal entries. -/
theorem expansion (e x y u v z : R) :
    block e (x+y) (u+v) + e*z^2 =
    (1-e)*((x^2+y^2+u^2+v^2)/4 + (x*y+u*v)/2 -
      (x*u+x*v+y*u+y*v)/4) + e*z^2 := by
  unfold block
  grind

/-- Positive semidefiniteness of the five-variable real quadratic form. -/
theorem gram (e a b z : R) (he : 0 < e) (hu : e < 1) :
    0 ≤ block e a b + e*z^2 := by
  have hs := OrderedRing.sq_nonneg (a:=2*a-b)
  have hb := OrderedRing.sq_nonneg (a:=b)
  have hq : 0 ≤ a^2+b^2-a*b := by grind
  have h := OrderedRing.mul_nonneg (show 0 ≤ 1-e by grind) hq
  have hz := OrderedRing.mul_nonneg (Preorder.le_of_lt he) (OrderedRing.sq_nonneg (a:=z))
  unfold block
  grind

def total (e a b : R) := block e a b + (block e (2-a) (2-b) + e)

noncomputable def error (e a b : R) :=
  mag (block e a b / total e a b - fine e a b)

theorem both_outcomes (e a b : R) (ht : 0 < total e a b) :
    (error e a b +
      mag ((block e (2-a) (2-b)+e) / total e a b - (fine e (2-a) (2-b)+e))) / 2 =
      error e a b := by
  have hf : fine e a b + (fine e (2-a) (2-b)+e) = 1 := by unfold fine; grind
  have hq : block e a b / total e a b +
      (block e (2-a) (2-b)+e) / total e a b = 1 := by
    have h : block e a b + (block e (2-a) (2-b)+e) = total e a b := rfl
    generalize total e a b = D at *
    grind
  have hm := equal_errors (x:=(block e (2-a) (2-b)+e) / total e a b - (fine e (2-a) (2-b)+e))
    (y:=block e a b / total e a b - fine e a b) (by grind)
  unfold error
  rw [hm]
  grind

def same (e : R) := e*(1-e)/(2*(2-e))
def cross (e : R) := e*(1-e)/(2*(1+e))

private theorem scale_eq {x y t u : R} (ht : 0 < t) (h : x-y*t = u) :
    mag (x/t - y) = mag u / t := by
  have hm : (x/t - y)*t = u := by grind
  have h₁ : mag (x/t-y)*t = mag u := by
    by_cases hx : 0 ≤ x/t - y
    · have := OrderedRing.mul_nonneg hx (Preorder.le_of_lt ht)
      rw [sign_plus hx,sign_plus (show 0 ≤ u by grind)]; exact hm
    · have := OrderedRing.mul_neg_of_neg_of_pos (show x/t - y < 0 by grind) ht
      rw [sign_minus (show x/t-y ≤ 0 by grind),sign_minus (show u ≤ 0 by grind)]
      grind
  grind

private theorem error_same (e a b : R) (he : 0 < e) (hu : e < 1)
    (ha : (a=2 ∧ b=0) ∨ (a=0 ∧ b=2)) :
    0 < total e a b ∧ error e a b = same e := by
  have ht : total e a b = 2-e := by unfold total block; grind
  have hg : block e a b = 1-e := by unfold block; grind
  have hf : fine e a b = (1-e)/2 := by unfold fine; grind
  have hn := OrderedRing.mul_nonneg (Preorder.le_of_lt he) (show 0 ≤ 1-e by grind)
  unfold error same
  rw [ht,hg,hf]
  have ht' : 0 < 2-e := by grind
  rw [scale_eq (u:=e*(1-e)/2) ht' (by grind)]
  have hm : mag (e*(1-e)/2) = e*(1-e)/2 := sign_plus (by grind)
  rw [hm]
  grind

private theorem error_cross (e : R) (he : 0 < e) (hu : e < 1) :
    0 < total e 1 1 ∧ error e 1 1 = cross e := by
  have ht : total e 1 1 = (1+e)/2 := by unfold total block; grind
  have hg : block e 1 1 = (1-e)/4 := by unfold block; grind
  have hf : fine e 1 1 = (1-e)/2 := by unfold fine; grind
  have hn := OrderedRing.mul_nonneg (Preorder.le_of_lt he) (show 0 ≤ 1-e by grind)
  unfold error cross
  rw [ht,hg,hf]
  have ht' : 0 < (1+e)/2 := by grind
  rw [scale_eq (u:=-(e*(1-e)/4)) ht' (by grind)]
  have hm : mag (-(e*(1-e)/4)) = e*(1-e)/4 := by
    rw [sign_minus (show -(e*(1-e)/4) ≤ 0 by grind)]
    grind
  rw [hm]
  grind

def bit (i : Bool) : R := if i then 1 else 0
def count (i j : Bool) : R := (bit i : R) + bit j

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem counts (i j : Bool) :
    (count i j : R) = 0 ∨ (count i j : R) = 1 ∨ (count i j : R) = 2 := by
  cases i <;> cases j <;> simp only [count,bit] <;> grind

/-- In each of the two groups, membership is given by two Boolean variables. -/
noncomputable def splitError (e : R) (i j k l : Bool) :=
  error e (count i j) (count k l)

/-- Classify all splits, also allowing the empty first side at error zero. -/
theorem classify (e : R) (he : 0 < e) (hu : e < 1)
    (i j k l : Bool) :
    0 < total e (count i j) (count k l) ∧
    (splitError e i j k l = 0 ∨ splitError e i j k l = same e ∨
     splitError e i j k l = cross e) := by
  have ha := counts (R:=R) i j
  have hb := counts (R:=R) k l
  unfold splitError
  generalize (count i j : R) = a at *
  generalize (count k l : R) = b at *
  by_cases hp : (a=2 ∧ b=0) ∨ (a=0 ∧ b=2)
  · obtain ⟨h₁,h₂⟩ := error_same e a b he hu hp
    exact ⟨h₁, Or.inr (Or.inl h₂)⟩
  by_cases hx : a=1 ∧ b=1
  · rw [hx.1, hx.2]
    obtain ⟨h₁,h₂⟩ := error_cross e he hu
    exact ⟨h₁, Or.inr (Or.inr h₂)⟩
  have h : total e a b = 1 ∧ block e a b = fine e a b := by
    unfold total block fine
    rcases ha with h|h|h <;> rcases hb with j|j|j <;> subst a <;> subst b <;> grind
  refine ⟨by grind, Or.inl ?_⟩
  unfold error
  rw [h.1,h.2]
  have hz : fine e a b / 1 - fine e a b = 0 := by grind
  rw [hz, sign_plus (show (0:R) ≤ 0 by grind)]

private theorem ratio_le {x y z : R} (hx : 0 ≤ x) (hy : 0 < y) (hz : y ≤ z) :
    0 ≤ x/z ∧ x/z ≤ x/y := by
  have hz0 : 0 < z := by grind
  have h₀ := OrderedRing.mul_nonneg hx (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hz0))
  have hxz : 0 ≤ x/z := by grind
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hz hxz
  have h₂ : x/z * y ≤ x/y * y := by
    rw [show x/y * y = z * (x/z) by grind, show x/z * y = y * (x/z) by grind]
    exact h₁
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right h₂
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hy))
  refine ⟨hxz, ?_⟩
  simpa only [Semiring.mul_assoc, Field.mul_inv_cancel (Preorder.ne_of_gt hy),
    Semiring.mul_one] using h₃

open Classical in
noncomputable def maximum (e : R) := if e ≤ 1/2 then cross e else same e

theorem compare_branches (e : R) (he : 0 < e) (hu : e < 1) :
    0 ≤ maximum e ∧ same e ≤ maximum e ∧ cross e ≤ maximum e := by
  have hn := OrderedRing.mul_nonneg (Preorder.le_of_lt he) (show 0 ≤ 1-e by grind)
  unfold maximum cross same
  split
  · have h := ratio_le hn (y:=2*(1+e)) (z:=2*(2-e)) (by grind) (by grind)
    grind
  · have h := ratio_le hn (y:=2*(2-e)) (z:=2*(1+e)) (by grind) (by grind)
    grind

/-- The exact maximum over the 15 binary splits, attained by 12 or 13. -/
theorem binary_max (e : R) (he : 0 < e) (hu : e < 1) :
    (∀ i j k l : Bool, (i || j || k || l) = true →
      splitError e i j k l ≤ maximum e) ∧
    (splitError e true true false false = maximum e ∨
     splitError e true false true false = maximum e) := by
  constructor
  · intro i j k l _
    have h := (classify e he hu i j k l).2
    have hm := compare_branches e he hu
    grind
  · have hs := (error_same e 2 0 he hu (by grind)).2
    have hx := (error_cross e he hu).2
    unfold splitError count bit maximum
    split <;> grind

theorem counterexample :
    splitError (3/4:R) true true false false = 3/40 ∧
    splitError (3/4:R) true false true false = 3/56 ∧
    cross (3/4:R) < maximum (3/4:R) := by
  have hs := (error_same (3/4:R) 2 0 (by grind) (by grind) (by grind)).2
  have hx := (error_cross (3/4:R) (by grind) (by grind)).2
  unfold splitError count bit maximum
  rw [if_neg (show ¬((3/4:R) ≤ 1/2) by grind)]
  unfold cross same at *
  grind

/-- Direct evaluation at 12|3|45. The fifth path occurs only in the
last block, and weights are normalized after forming the blocks. -/
noncomputable def three (e : R) :=
  let Z := block e 2 0 + block e 0 1 + (block e 0 1 + e)
  (mag (block e 2 0 / Z - fine e 2 0) +
   mag (block e 0 1 / Z - fine e 0 1) +
   mag ((block e 0 1 + e) / Z - (fine e 0 1 + e)))/2

theorem three_result (e : R) (he : 0 < e) (hu : e < 1) :
    three e = (1-e^2)/(2*(3-e)) := by
  have hz : block e 2 0 + block e 0 1 + (block e 0 1 + e) = (3-e)/2 := by
    unfold block
    grind
  have ht : 0 < (3-e)/2 := by grind
  have h₁ : 0 ≤ (1-e)*(1+e) :=
    OrderedRing.mul_nonneg (by grind) (by grind)
  have h₂ := OrderedRing.sq_nonneg (a:=1-e)
  have h₃ : 0 ≤ (1-e)*(1+3*e) :=
    OrderedRing.mul_nonneg (by grind) (by grind)
  unfold three
  dsimp only
  rw [hz]
  rw [scale_eq (u:=(1-e^2)/4) ht (by unfold block fine; grind)]
  rw [scale_eq (u:=-((1-e)^2/8)) ht (by unfold block fine; grind)]
  rw [scale_eq (u:=-((1-e)*(1+3*e)/8)) ht (by unfold block fine; grind)]
  rw [sign_plus (show 0 ≤ (1-e^2)/4 by grind)]
  rw [sign_minus (show -((1-e)^2/8) ≤ 0 by grind)]
  rw [sign_minus (show -((1-e)*(1+3*e)/8) ≤ 0 by grind)]
  grind

private theorem cancel_le {x y t : R} (ht : 0 < t) (h : x*t ≤ y*t) : x ≤ y := by
  have h' := OrderedRing.mul_le_mul_of_nonneg_right h
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr ht))
  simpa only [Semiring.mul_assoc, Field.mul_inv_cancel (Preorder.ne_of_gt ht),
    Semiring.mul_one] using h'

/-- Explicit moduli for the vanishing binary error and the persistent
three-outcome discrepancy as the fifth path loses its mass. -/
theorem stability_gap (e : R) (he : 0 < e) (hu : e < 1) :
    (0 ≤ maximum e ∧ maximum e ≤ e/2) ∧
    mag (three e - 1/6) ≤ e/6 := by
  have he₂ := OrderedRing.sq_nonneg (a:=e)
  refine ⟨⟨(compare_branches e he hu).1, ?_⟩, ?_⟩
  · unfold maximum cross same
    split
    · have ht : 0 < 2*(1+e) := by grind
      apply cancel_le ht
      have heq : e*(1-e)/(2*(1+e)) * (2*(1+e)) = e*(1-e) := by grind
      grind
    · have ht : 0 < 2*(2-e) := by grind
      apply cancel_le ht
      have heq : e*(1-e)/(2*(2-e)) * (2*(2-e)) = e*(1-e) := by grind
      grind
  · have ht : 0 < 2*(3-e) := by grind
    have heq : three e * (2*(3-e)) = 1-e^2 := by
      rw [three_result e he hu]
      grind
    have hp := OrderedRing.mul_nonneg (Preorder.le_of_lt he) (show 0 ≤ 1-e by grind)
    unfold mag
    split <;> apply cancel_le ht <;> grind

end FifthPath
