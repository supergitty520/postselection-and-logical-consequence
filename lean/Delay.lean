import Std

/-!
# Three equally spaced delays

The Cayley--Hamilton identity is entrywise over any commutative ring.
In the scalar inequalities a,b,c are norms of the counterevent amplitudes
at the three delays. The unitary norm and triangle bounds giving c ≤ a + 2b
are inputs. The final example is a real rotation through twice an angle
whose cosine and sine are x and y. No trigonometry or probability theory
is required here.
-/

namespace Delay
open Std Lean.Grind

/-- Entries of U² = (tr U) U − (det U) I in row-major order. -/
theorem cayley_hamilton {K : Type u} [CommRing K] (a b c d : K) :
    a*a + b*c = (a+d)*a - (a*d-b*c) ∧
    a*b + b*d = (a+d)*b ∧
    c*a + d*c = (a+d)*c ∧
    c*b + d*d = (a+d)*d - (a*d-b*c) := by
  grind

variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- The gap in the second inequality is exactly 2(a−b)². -/
theorem squared_bound {a b c : R} (hc : 0 ≤ c) (h : c ≤ a + 2*b) :
    c^2 ≤ 3*a^2 + 6*b^2 := by
  have := OrderedRing.mul_nonneg (show 0 ≤ a + 2*b - c by grind)
    (show 0 ≤ a + 2*b + c by grind)
  have := OrderedRing.sq_nonneg (a:=a-b)
  grind

theorem common_bound {a b c e : R} (hc : 0 ≤ c) (h : c ≤ a + 2*b)
    (ha : a^2 ≤ e) (hb : b^2 ≤ e) : c^2 ≤ 9*e := by
  have := squared_bound hc h
  grind

/-- The interval bounds could include both sampling and calibration error. -/
theorem interval_test {p q r u v l : R} (hp : p ≤ u) (hq : q ≤ v)
    (hr : l ≤ r) (h : 3*u + 6*v < l) : ¬ r ≤ 3*p + 6*q := by
  grind

/-- Equal radii contribute ten times the radius to the signed contrast. -/
theorem contrast_error {p q r x y z d : R} (hp : p ≤ x+d) (hq : q ≤ y+d)
    (hr : z-d ≤ r) (h : r ≤ 3*p + 6*q) : z - 3*x - 6*y ≤ 10*d := by
  grind

/-- Set C=x²−y², S=2xy. The rotation [[C,−S],[S,C]] maps (x,−y)
to (x,y). The next second coordinate gives the triple-angle polynomial. -/
theorem rotation (x y : R) (h : x^2 + y^2 = 1) :
    let C := x^2 - y^2
    let S := 2*x*y
    C^2 + S^2 = 1 ∧ C*x - S*(-y) = x ∧ S*x + C*(-y) = y ∧
      (S*x + C*y)^2 = (3 - 4*y^2)^2 * y^2 := by
  dsimp
  have hx : x^2 = 1 - y^2 := by grind
  have h₁ : (x^2 - y^2)^2 + (2*x*y)^2 = (x^2 + y^2)^2 := by grind
  have h₂ : (x^2 - y^2)*x - 2*x*y*(-y) = (x^2 + y^2)*x := by grind
  have h₃ : 2*x*y*x + (x^2 - y^2)*(-y) = (x^2 + y^2)*y := by grind
  have h₄ : 2*x*y*x + (x^2 - y^2)*y = (3*x^2 - y^2)*y := by grind
  rw [h₁,h₂,h₃,h₄,h,hx]
  grind

/-- Explicit error bound for the ratio as the first two probabilities
approach zero through positive values. -/
theorem sharp_modulus {e : R} (he : 0 < e) (hu : e ≤ 1) :
    0 ≤ 9 - (3 - 4*e)^2 ∧ 9 - (3 - 4*e)^2 ≤ 24*e := by
  have := OrderedRing.mul_nonneg (Preorder.le_of_lt he) (show 0 ≤ 1-e by grind)
  have := OrderedRing.sq_nonneg (a:=e)
  grind

private theorem le_from_squares {x y : R} (hy : 0 ≤ y) (h : x^2 ≤ y^2) :
    x ≤ y := by
  by_cases hx : x ≤ y
  · exact hx
  · have := OrderedRing.mul_pos (show 0 < x-y by grind) (show 0 < x+y by grind)
    grind

/-- Interval rejection at the level of norms, before squaring the sum.
Only the right member of each square comparison needs to be nonnegative. -/
theorem norm_interval_test {a b c u v l : R} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : 0 ≤ c) (ha : a^2 ≤ u^2) (hb : b^2 ≤ v^2) (hl : l^2 ≤ c^2)
    (h : u + 2*v < l) : ¬ c ≤ a + 2*b := by
  have h₁ := le_from_squares hu ha
  have h₂ := le_from_squares hv hb
  have h₃ := le_from_squares hc hl
  grind

open Classical in
/-- If the lower probability endpoint is clipped at zero, its square
root is still a lower bound for the third amplitude norm. -/
theorem clipped_lower {c z r l : R} (hc : 0 ≤ c) (hz : z-r ≤ c^2)
    (hl : l^2 = if z-r ≤ 0 then 0 else z-r) : l ≤ c := by
  apply le_from_squares hc
  have := OrderedRing.sq_nonneg (a:=c)
  grind

end Delay
