import Std

/-!
# Four-path classification and sharp total variation bound

All scalars are in an arbitrary linearly ordered field. The inputs to the theorems
are four strictly positive normalized fine probabilities, the six real interference
coefficients divided by the sum of singleton weights, and seven binary comparisons.
The Gram condition below is a universal inequality, not a numerical approximation.
No Hilbert space, instrument, or physical interpretation is postulated in the proofs.
-/

namespace FourBounds
open Std Lean.Grind
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Comparison with fine-grained mass p for one block, with internal real
interference u and complementary real interference v, in units of W. -/
def test (p u v : R) : Prop :=
  0 < 1 + u + v ∧ (p + u) / (1 + u + v) = p

/-- Six off-diagonal coefficients in the order 12,13,14,23,24,34.
Each coefficient already contains the factor of two. -/
def binary (p q r s a b c d e f : R) : Prop :=
  test p 0 (d+e+f) ∧ test q 0 (b+c+f) ∧
  test r 0 (a+c+e) ∧ test s 0 (a+b+d) ∧
  test (p+q) a f ∧ test (p+r) b e ∧ test (p+s) c d

def psd (p q r s a b c d e f : R) : Prop :=
  ∀ x y z w : R, 0 ≤
    p*x^2 + q*y^2 + r*z^2 + s*w^2 +
    a*x*y + b*x*z + c*x*w + d*y*z + e*y*w + f*z*w

private theorem singleton {p v : R} (hp : 0 < p) (h : test p 0 v) : v = 0 := by
  obtain ⟨h₁,h₂⟩ := h
  grind

private theorem balanced {p u : R} (h : test p u u) : u = 0 ∨ 2*p = 1 := by
  obtain ⟨h₁,h₂⟩ := h
  grind

theorem eliminate {p q r s a b c d e f : R}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (h : binary p q r s a b c d e f) :
    f = a ∧ e = b ∧ d = c ∧ a+b+c = 0 ∧
    (a = 0 ∨ 2*(p+q) = 1) ∧ (b = 0 ∨ 2*(p+r) = 1) ∧
    (c = 0 ∨ 2*(p+s) = 1) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  have h1 := singleton hp h₁
  have h2 := singleton hq h₂
  have h3 := singleton hr h₃
  have h4 := singleton hs h₄
  have hf : f = a := by grind
  have he : e = b := by grind
  have hd : d = c := by grind
  rw [hf] at h₅
  rw [he] at h₆
  rw [hd] at h₇
  exact ⟨hf, he, hd, by grind, balanced h₅, balanced h₆, balanced h₇⟩

theorem paired {p q r s a b c d e f : R}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hone : p+q+r+s = 1)
    (h : binary p q r s a b c d e f)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) :
    (p = q ∧ r = s) ∨ (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  have h' := eliminate hp hq hr hs h
  grind

theorem gramBounds {p q r s a b c d e f : R}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hone : p+q+r+s = 1)
    (h : binary p q r s a b c d e f)
    (G : psd p q r s a b c d e f) :
    -1 ≤ 4*a ∧ 2*a ≤ 1 ∧ (a = 0 ∨ 2*(p+q) = 1) := by
  have ⟨hf,he,hd,hh,ha,_,_⟩ := eliminate hp hq hr hs h
  have hminus := G 1 1 (-1) (-1)
  have hplus := G 1 (-1) 0 0
  grind

open Classical in
noncomputable def mag (x : R) := if 0 ≤ x then x else -x

private theorem magScale (x : R) {t : R} (ht : 0 < t) : mag x * t = mag (x*t) := by
  by_cases hx : 0 ≤ x
  · have := OrderedRing.mul_nonneg hx (Preorder.le_of_lt ht)
    unfold mag; grind
  · have := OrderedRing.mul_neg_of_neg_of_pos (show x < 0 by grind) ht
    unfold mag; grind

private theorem cancelLE {t a b : R} (ht : 0 < t) (h : a*t ≤ b*t) : a ≤ b := by
  have := OrderedRing.mul_le_mul_of_nonneg_right h
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr ht))
  simpa [Semiring.mul_assoc, Field.mul_inv_cancel (Preorder.ne_of_gt ht),
    Semiring.mul_one] using this

/-- Total variation distance for the three outcomes after merging a pair
of combined fine mass m and interference u. The remaining masses are r,s. -/
noncomputable def tv (m r s u : R) :=
  (mag ((m+u)/(1+u)-m) + mag (r/(1+u)-r) + mag (s/(1+u)-s))/2

private theorem magSum {x y z : R} (hx : x+y+z = 0)
    (h : (0 ≤ y ∧ 0 ≤ z) ∨ (y ≤ 0 ∧ z ≤ 0)) :
    mag x + mag y + mag z = mag (2*x) := by
  unfold mag
  grind

theorem scaledTV {m r s u : R} (hr : 0 < r) (hs : 0 < s)
    (h1 : m+r+s=1) (h2 : u=0 ∨ 2*m=1) (ht : 0 < 1+u) :
    2 * tv m r s u * (1+u) = mag u := by
  have h₁ : ((m+u)/(1+u)-m)*(1+u) = u-m*u := by grind
  have h₂ : (r/(1+u)-r)*(1+u) = -(r*u) := by grind
  have h₃ : (s/(1+u)-s)*(1+u) = -(s*u) := by grind
  have h₄ : 2 * (u-m*u) = u := by grind
  have h₅ : (0 ≤ -(r*u) ∧ 0 ≤ -(s*u)) ∨ (-(r*u) ≤ 0 ∧ -(s*u) ≤ 0) := by
    by_cases hu : 0 ≤ u
    · have h₆ := OrderedRing.mul_nonneg (Preorder.le_of_lt hr) hu
      have h₇ := OrderedRing.mul_nonneg (Preorder.le_of_lt hs) hu
      grind
    · have h₆ := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (Preorder.le_of_lt hr) (show u ≤ 0 by grind)
      have h₇ := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (Preorder.le_of_lt hs) (show u ≤ 0 by grind)
      grind
  have h₈ := magSum (x:=u-m*u) (by grind) h₅
  rw [h₄] at h₈
  have h₉ := magScale ((m+u)/(1+u)-m) ht
  have h₁₀ := magScale (r/(1+u)-r) ht
  have h₁₁ := magScale (s/(1+u)-s) ht
  rw [h₁] at h₉
  rw [h₂] at h₁₀
  rw [h₃] at h₁₁
  unfold tv
  grind

theorem tvBound {m r s u : R} (hr : 0 < r) (hs : 0 < s)
    (h1 : m+r+s=1) (h2 : u=0 ∨ 2*m=1) (lo : -1 ≤ 4*u) (hi : 2*u ≤ 1) :
    tv m r s u ≤ 1/6 := by
  have ht : 0 < 1+u := by grind
  have h := scaledTV hr hs h1 h2 ht
  have hu : 3 * mag u ≤ 1+u := by unfold mag; grind
  apply cancelLE ht
  grind

/-- The four-path bound from all seven binary comparisons and Gram
positivity. The chosen merged pair is labelled 12; labels are arbitrary. -/
theorem fourBound {p q r s a b c d e f : R}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hone : p+q+r+s = 1)
    (h : binary p q r s a b c d e f)
    (G : psd p q r s a b c d e f) :
    0 < 1+a ∧ tv (p+q) r s a ≤ 1/6 := by
  obtain ⟨lo,hi,hbal⟩ := gramBounds hp hq hr hs hone h G
  exact ⟨by grind, tvBound hr hs hone hbal lo hi⟩

theorem witnessGram :
    psd (1/4:R) (1/4) (1/4) (1/4) (1/2) (-1/4) (-1/4) (-1/4) (-1/4) (1/2) := by
  intro x y z w
  have h₁ := OrderedRing.sq_nonneg (a:=2*(x+y)-(z+w))
  have h₂ := OrderedRing.sq_nonneg (a:=z+w)
  have he : 16 * ((1/4)*x^2 + (1/4)*y^2 + (1/4)*z^2 + (1/4)*w^2 +
    (1/2)*x*y + (-1/4)*x*z + (-1/4)*x*w + (-1/4)*y*z + (-1/4)*y*w + (1/2)*z*w)
    = (2*(x+y)-(z+w))^2 + 3*(z+w)^2 := by grind
  grind

theorem witnessBinary :
    binary (1/4:R) (1/4) (1/4) (1/4) (1/2) (-1/4) (-1/4) (-1/4) (-1/4) (1/2) := by
  unfold binary test
  grind

theorem witnessTV : tv ((1/4:R)+1/4) (1/4) (1/4) (1/2) = 1/6 := by
  have h := scaledTV (m:=((1/4:R)+1/4)) (r:=(1/4:R)) (s:=(1/4:R)) (u:=(1/2:R))
    (by grind) (by grind) (by grind) (by grind) (by grind)
  have hm : mag (1/2:R) = 1/2 := by
    have hx : (0:R) ≤ 1/2 := by grind
    exact if_pos hx
  rw [hm] at h
  grind

/-- Numerical upper bound simultaneously for all six possible three-block partitions. -/
theorem allSix {p q r s a b c d e f : R}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hone : p+q+r+s = 1)
    (h : binary p q r s a b c d e f)
    (G : psd p q r s a b c d e f) :
    (0 < 1+a ∧ tv (p+q) r s a ≤ 1/6) ∧
    (0 < 1+b ∧ tv (p+r) q s b ≤ 1/6) ∧
    (0 < 1+c ∧ tv (p+s) q r c ≤ 1/6) ∧
    (0 < 1+d ∧ tv (q+r) p s d ≤ 1/6) ∧
    (0 < 1+e ∧ tv (q+s) p r e ≤ 1/6) ∧
    (0 < 1+f ∧ tv (r+s) p q f ≤ 1/6) := by
  have first := fourBound hp hq hr hs hone h G
  obtain ⟨hf,he,hd,hh,ha,hb,hc⟩ := eliminate hp hq hr hs h
  obtain ⟨la,ua,_⟩ := gramBounds hp hq hr hs hone h G
  have lb : -1 ≤ 4*b := by have := G 1 (-1) 1 (-1); grind
  have lc : -1 ≤ 4*c := by have := G 1 (-1) (-1) 1; grind
  have ub : 2*b ≤ 1 := by have := G 1 0 (-1) 0; grind
  have uc : 2*c ≤ 1 := by have := G 1 0 0 (-1); grind
  rw [hf,he,hd]
  exact ⟨first,
    ⟨by grind, tvBound hq hs (by grind) hb lb ub⟩,
    ⟨by grind, tvBound hq hr (by grind) hc lc uc⟩,
    ⟨by grind, tvBound hp hs (by grind) (by grind) lc uc⟩,
    ⟨by grind, tvBound hp hr (by grind) (by grind) lb ub⟩,
    ⟨by grind, tvBound hp hq (by grind) (by grind) la ua⟩⟩

/-- Conversely, the linear constraints and balance conditions suffice when
the three double-pair tests have strictly positive denominators. -/
theorem converse {p q r s a b c d e f : R}
    (hf : f = a) (he : e = b) (hd : d = c)
    (hh : a+b+c = 0) (ha : a = 0 ∨ 2*(p+q) = 1)
    (hb : b = 0 ∨ 2*(p+r) = 1) (hc : c = 0 ∨ 2*(p+s) = 1)
    (pa : 0 < 1+a+a) (pb : 0 < 1+b+b) (pc : 0 < 1+c+c) :
    binary p q r s a b c d e f := by
  have single : ∀ (x v : R), v = 0 → test x 0 v := by
    intro x v hv
    unfold test
    grind
  have pair : ∀ (x u : R), (u = 0 ∨ 2*x = 1) → 0 < 1+u+u → test x u u := by
    intro x u hu hd'
    unfold test
    grind
  rw [hf,he,hd]
  exact ⟨single _ _ (by grind),single _ _ (by grind),single _ _ (by grind),
    single _ _ hh,pair _ _ ha pa,pair _ _ hb pb,pair _ _ hc pc⟩

theorem sharp :
    ∃ p q r s a b c d e f : R, 0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < s ∧ p+q+r+s=1 ∧
    binary p q r s a b c d e f ∧ psd p q r s a b c d e f ∧
    0 < 1+a ∧ tv (p+q) r s a = 1/6 := by
  exact ⟨1/4,1/4,1/4,1/4,1/2,-1/4,-1/4,-1/4,-1/4,1/2,
    by grind, by grind, by grind, by grind, by grind, witnessBinary,
    witnessGram, by grind, witnessTV⟩

#print axioms eliminate
#print axioms paired
#print axioms converse
#print axioms gramBounds
#print axioms scaledTV
#print axioms fourBound
#print axioms allSix
#print axioms sharp
end FourBounds
