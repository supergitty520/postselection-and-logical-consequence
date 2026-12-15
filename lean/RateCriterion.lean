import Std
import FourBounds

/-!
# Four-path rate criterion

The six coefficients are twice the real off-diagonal entries, in the order
12, 13, 14, 23, 24, 34. We reduce the subset capacity inequalities to tests on
three rates and four diagonal entries. The link from these inequalities to
an instrument model requires a separate realization argument.
-/

namespace RateCriterion
open Std Lean.Grind FourBounds
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- The four singleton vs. complement comparisons. -/
def singles (p q r s a b c d e f : R) : Prop :=
  test p 0 (d+e+f) ∧ test q 0 (b+c+f) ∧
  test r 0 (a+c+e) ∧ test s 0 (a+b+d)

private theorem cancel_single {p v : R} (hp : 0 < p) (h : test p 0 v) :
    v = 0 := by
  obtain ⟨h₁,h₂⟩ := h
  grind

theorem opposite {p q r s a b c d e f : R}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (h : singles p q r s a b c d e f) :
    f = a ∧ e = b ∧ d = c ∧ a+b+c = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have e₁ := cancel_single hp h₁
  have e₂ := cancel_single hq h₂
  have e₃ := cancel_single hr h₃
  have e₄ := cancel_single hs h₄
  grind

/-- The total success rate of a two-pair partition after identifying opposite edges. -/
def rate (a : R) := (1+2*a)/4

/-- Each two-block rate is the sum of the two joint weights. -/
def matching (p q r s a f : R) := (p+q+a)/4 + (r+s+f)/4

theorem matching_rates {p q r s a b c d e f : R}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hone : p+q+r+s = 1) (h : singles p q r s a b c d e f) :
    matching p q r s a f = rate a ∧
    matching p r q s b e = rate b ∧
    matching p s q r c d = rate c := by
  obtain ⟨hf, he, hd, _⟩ := opposite hp hq hr hs h
  unfold matching rate
  grind

def triangles (a b c : R) : Prop :=
  rate a ≤ rate b + rate c ∧ rate b ≤ rate a + rate c ∧ rate c ≤ rate a + rate b

def ceiling (a b c : R) : Prop :=
  rate a ≤ 3/8 ∧ rate b ≤ 3/8 ∧ rate c ≤ 3/8

open Classical in
noncomputable def larger (x y : R) : R := if x ≤ y then y else x

noncomputable def largest (p q r s : R) : R := larger (larger p q) (larger r s)
noncomputable def peak (a b c : R) : R := larger (larger (mag a) (mag b)) (mag c)

private theorem larger_le {x y z : R} : larger x y ≤ z ↔ x ≤ z ∧ y ≤ z := by
  unfold larger
  grind

private theorem peak_le {a b c z : R} :
    peak a b c ≤ z ↔ mag a ≤ z ∧ mag b ≤ z ∧ mag c ≤ z := by
  simp only [peak, larger_le]
  grind

private theorem mag_le {x y : R} : mag x ≤ y ↔ x ≤ y ∧ -x ≤ y := by
  unfold mag
  grind

theorem rate_identity (a b c : R) (h : a+b+c = 0) :
    rate a + rate b + rate c = 3/4 ∧
    peak a b c = 2*peak (rate a-1/4) (rate b-1/4) (rate c-1/4) := by
  have eq (t : R) : mag t = 2*mag (rate t - 1/4) := by
    rw [show rate t - 1/4 = t/2 by unfold rate; grind]
    unfold mag
    split <;> split <;> grind
  have twice (x y : R) : larger (2*x) (2*y) = 2 * larger x y := by
    unfold larger
    grind
  constructor
  · unfold rate; grind
  · unfold peak
    rw [eq a, eq b, eq c, twice, twice]

theorem demand (a b c : R) (h : a+b+c = 0) :
    mag a + mag b + mag c = 2*peak a b c := by
  unfold peak larger mag
  grind (splits := 15)

/-- All six two-element capacities, for an arbitrary tuple of six edge values. -/
def pairs (p q r s a b c d e f : R) : Prop :=
  mag a ≤ p+q ∧ mag b ≤ p+r ∧ mag c ≤ p+s ∧
  mag d ≤ q+r ∧ mag e ≤ q+s ∧ mag f ≤ r+s

/-- All subset inequalities, with singleton inequalities included. -/
def capacities (p q r s a b c d e f : R) : Prop :=
  (0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ s) ∧ pairs p q r s a b c d e f ∧
  mag d + mag e + mag f ≤ q+r+s ∧
  mag b + mag c + mag f ≤ p+r+s ∧
  mag a + mag c + mag e ≤ p+q+s ∧
  mag a + mag b + mag d ≤ p+q+r ∧
  mag a + mag b + mag c + mag d + mag e + mag f ≤ p+q+r+s

theorem gram_pairs {p q r s a b c d e f : R} (G : psd p q r s a b c d e f) :
    pairs p q r s a b c d e f := by
  have xa := G 1 1 0 0
  have ya := G 1 (-1) 0 0
  have xb := G 1 0 1 0
  have yb := G 1 0 (-1) 0
  have xc := G 1 0 0 1
  have yc := G 1 0 0 (-1)
  have xd := G 0 1 1 0
  have yd := G 0 1 (-1) 0
  have xe := G 0 1 0 1
  have ye := G 0 1 0 (-1)
  have xf := G 0 0 1 1
  have yf := G 0 0 1 (-1)
  simp only [pairs,mag_le]
  grind

theorem gram_floor {p q r s a b c : R} (hone : p+q+r+s = 1) (h : a+b+c = 0)
    (G : psd p q r s a b c c b a) :
    -1 ≤ 4*a ∧ -1 ≤ 4*b ∧ -1 ≤ 4*c := by
  have xa := G 1 1 (-1) (-1)
  have xb := G 1 (-1) 1 (-1)
  have xc := G 1 (-1) (-1) 1
  grind

theorem triangles_iff_ceiling {a b c : R} (h : a+b+c = 0) :
    triangles a b c ↔ ceiling a b c := by
  have := (rate_identity a b c h).1
  unfold triangles ceiling
  grind

theorem triangles_iff_peak {a b c : R} (h : a+b+c = 0)
    (low : -1 ≤ 4*a ∧ -1 ≤ 4*b ∧ -1 ≤ 4*c) :
    triangles a b c ↔ 4*peak a b c ≤ 1 := by
  have he : 4 * peak a b c ≤ 1 ↔ peak a b c ≤ 1/4 := by grind
  rw [triangles_iff_ceiling h, he, peak_le]
  simp only [ceiling, rate, mag_le]
  grind

/-- The four three-element capacities and the full one are the only
additional constraints after the two-element checks. -/
theorem capacity_formula {p q r s a b c : R}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hone : p+q+r+s = 1) (h : a+b+c = 0)
    (hpair : pairs p q r s a b c c b a) :
    capacities p q r s a b c c b a ↔
    4*peak a b c ≤ 1 ∧ 2*peak a b c ≤ 1-largest p q r s := by
  have he : 2*peak a b c ≤ 1-largest p q r s ↔
      largest p q r s ≤ 1-2*peak a b c := by grind
  have hl := demand a b c h
  rw [he]
  simp only [capacities, largest, larger_le]
  grind (splits := 14)

/-- The two numerical tests for the case of singleton comparisons only.
Each rate for a matching is (1+2a)/4 after the opposite edges are equated. -/
theorem singles_criterion {p q r s a b c d e f : R}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hone : p+q+r+s = 1) (h : singles p q r s a b c d e f)
    (G : psd p q r s a b c d e f) :
    capacities p q r s a b c d e f ↔
    triangles a b c ∧ 2*peak a b c ≤ 1-largest p q r s := by
  obtain ⟨hf, he, hd, hz⟩ := opposite hp hq hr hs h
  subst f e d
  rw [capacity_formula hp hq hr hs hone hz (gram_pairs G),
      triangles_iff_peak hz (gram_floor hone hz G)]

theorem singles_small_max {p q r s a b c d e f : R}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hone : p+q+r+s = 1) (h : singles p q r s a b c d e f)
    (G : psd p q r s a b c d e f) (hmax : largest p q r s ≤ 1/2) :
    capacities p q r s a b c d e f ↔ triangles a b c := by
  rw [singles_criterion hp hq hr hs hone h G]
  obtain ⟨hf, he, hd, hz⟩ := opposite hp hq hr hs h
  subst f e d
  rw [triangles_iff_peak hz (gram_floor hone hz G)]
  grind

private theorem drop_local {p q r s a b c : R}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hone : p+q+r+s = 1)
    (ha : a = 0 ∨ 2*(p+q) = 1) (hb : b = 0 ∨ 2*(p+r) = 1)
    (hc : c = 0 ∨ 2*(p+s) = 1)
    (h : 4*peak a b c ≤ 1) : 2*peak a b c ≤ 1-largest p q r s := by
  have he : 2*peak a b c ≤ 1-largest p q r s ↔
      largest p q r s ≤ 1-2*peak a b c := by grind
  rw [he]
  simp only [largest,larger_le]
  have h0 : peak (0:R) 0 0 = 0 := by unfold peak larger mag; grind
  grind (splits := 14)

/-- Under the seven binary comparisons, the local tests become redundant. -/
theorem binary_criterion {p q r s a b c d e f : R}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hone : p+q+r+s = 1) (h : binary p q r s a b c d e f)
    (G : psd p q r s a b c d e f) :
    (capacities p q r s a b c d e f ↔ triangles a b c) ∧
    (triangles a b c ↔ ceiling a b c) ∧
    (triangles a b c ↔ 4*peak a b c ≤ 1) := by
  obtain ⟨hf, he, hd, hz, ha, hb, hc⟩ := eliminate hp hq hr hs h
  subst f e d
  have ht := triangles_iff_peak hz (gram_floor hone hz G)
  refine ⟨?_, triangles_iff_ceiling hz, ht⟩
  rw [capacity_formula hp hq hr hs hone hz (gram_pairs G), ht]
  exact ⟨And.left, fun h₁ => ⟨h₁, drop_local hp hq hr hs hone ha hb hc h₁⟩⟩

theorem nonuniform {p q r s a b c d e f : R}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hone : p+q+r+s = 1) (h : binary p q r s a b c d e f)
    (G : psd p q r s a b c d e f) (hne : ¬ (p=q ∧ q=r ∧ r=s)) :
    capacities p q r s a b c d e f := by
  have ht := binary_criterion hp hq hr hs hone h G
  apply ht.1.mpr
  apply ht.2.1.mpr
  obtain ⟨hf, he, hd, hz, ha, hb, hc⟩ := eliminate hp hq hr hs h
  subst f e d
  have hl := gram_floor hone hz G
  unfold ceiling rate
  grind (splits := 16)

/-!
The next calculation concerns the weak minimax problem in the note. Let
x, y, z, t be the four deviations of prescreened masses from pᵢ/4.
The block costs are absolute differences. Their interpretation as minimum
flip probabilities requires the coupling argument in the paper.
-/

def oneCost (x y z t D : R) : Prop := mag x + mag (y+z+t) ≤ D

def twoCost (a x y z t D : R) : Prop :=
  mag (a/4-x-y) + mag (a/4-z-t) ≤ D

def threeCost (a x y z t D : R) : Prop :=
  mag (a/4-x-y) + mag z + mag t ≤ D

/-- Enumeration of the 1 + 4 + 3 + 6 + 1 partitions. This uses opposite
coefficients and zero sum, so all three-point blocks have zero interference. -/
def allCosts (a b c x y z t D : R) : Prop :=
  mag (x+y+z+t) ≤ D ∧
  oneCost x y z t D ∧ oneCost y x z t D ∧ oneCost z x y t D ∧ oneCost t x y z D ∧
  twoCost a x y z t D ∧ twoCost b x z y t D ∧ twoCost c x t y z D ∧
  threeCost a x y z t D ∧ threeCost b x z y t D ∧ threeCost c x t y z D ∧
  threeCost c y z x t D ∧ threeCost b y t x z D ∧ threeCost a z t x y D ∧
  mag x + mag y + mag z + mag t ≤ D

def budget (p q r s a b c D : R) : Prop :=
  ∃ x y z t : R, x+y+z+t = 0 ∧
    (0 ≤ p/4+x ∧ p/4+x ≤ p) ∧ (0 ≤ q/4+y ∧ q/4+y ≤ q) ∧
    (0 ≤ r/4+z ∧ r/4+z ≤ r) ∧ (0 ≤ s/4+t ∧ s/4+t ≤ s) ∧
    allCosts a b c x y z t D

private theorem lower {a x y z t D : R} (hs : x+y+z+t = 0)
    (h : twoCost a x y z t D) : mag a ≤ 2*D := by
  unfold twoCost mag at h
  rw [mag_le]
  split at h <;> split at h <;> grind

private theorem zero_cost {a b c D : R} (h : peak a b c ≤ 2*D) :
    allCosts a b c 0 0 0 0 D := by
  have h₀ : mag (0:R) = 0 := by unfold mag; grind
  have div (u : R) : mag (u/4) = mag u /4 := by
    unfold mag
    split <;> split <;> grind
  have hp : 0 ≤ mag a := by unfold mag; grind
  obtain ⟨ha,hb,hc⟩ := peak_le.mp h
  have hz : (0:R) + 0 = 0 := by grind
  have hs (x : R) : x - 0 = x := by grind
  simp only [allCosts,oneCost,twoCost,threeCost,hz,hs,h₀,div]
  grind (splits := 20)

/-- Exact threshold for the block discrepancy budget over all fifteen
partitions. The zero-deviation vector attains the optimum. -/
theorem budget_iff {p q r s a b c D : R}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    budget p q r s a b c D ↔ peak a b c / 2 ≤ D := by
  constructor
  · rintro ⟨x,y,z,t,h0,_,_,_,_,_,_,_,_,_,ha,hb,hc,_⟩
    have hu : peak a b c ≤ 2*D :=
      peak_le.mpr ⟨lower h0 ha, lower (by grind) hb, lower (by grind) hc⟩
    grind
  · intro h
    exact ⟨0,0,0,0,by grind,by grind,by grind,by grind,by grind,zero_cost (by grind)⟩

theorem budget_minimum {p q r s : R}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (a b c : R) :
    budget p q r s a b c (peak a b c / 2) ∧
    ∀ D : R, budget p q r s a b c D → peak a b c / 2 ≤ D :=
  ⟨(budget_iff hp hq hr hs).mpr (by grind), fun _ => (budget_iff hp hq hr hs).mp⟩

theorem binary_eighth {p q r s a b c d e f : R}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hone : p+q+r+s = 1) (h : binary p q r s a b c d e f)
    (G : psd p q r s a b c d e f) :
    capacities p q r s a b c d e f ↔ budget p q r s a b c (1/8) := by
  have ht := binary_criterion hp hq hr hs hone h G
  rw [ht.1,ht.2.2,budget_iff hp hq hr hs]
  grind

/-! Same-rate counterexample. We give exact sum-of-squares certificates
for the two real matrices, including strict positivity off the origin. -/

def form (p q x y z t : R) : R :=
  p*x^2 + q*y^2 + q*z^2 + q*t^2 +
  (18/100)*x*y + (-9/100)*x*z + (-9/100)*x*t +
  (-9/100)*y*z + (-9/100)*y*t + (18/100)*z*t

def positiveDefinite (p q : R) : Prop :=
  ∀ x y z t : R, 0 ≤ form p q x y z t ∧
    (form p q x y z t = 0 → x=0 ∧ y=0 ∧ z=0 ∧ t=0)

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem example_gram {p q : R} (h : positiveDefinite p q) :
    psd p q q q (18/100) (-9/100) (-9/100) (-9/100) (-9/100) (18/100) :=
  fun x y z t => (h x y z t).1

private theorem zero_of_sq {x : R} (h : x^2 = 0) : x = 0 := by
  have h' : x*x = 0 := by grind
  exact (Field.of_mul_eq_zero h').elim id id

theorem positive_examples :
    positiveDefinite (1/4:R) (1/4) ∧ positiveDefinite (7/10:R) (1/10) := by
  constructor
  · intro x y z t
    have ha := OrderedRing.sq_nonneg (a:=x)
    have hb := OrderedRing.sq_nonneg (a:=y)
    have hc := OrderedRing.sq_nonneg (a:=x+y)
    have hd := OrderedRing.sq_nonneg (a:=x+y-z-t)
    have he := OrderedRing.sq_nonneg (a:=z+t)
    have hf := OrderedRing.sq_nonneg (a:=z-t)
    have hq : 200 * form (1/4) (1/4) x y z t =
        32*x^2 + 32*y^2 + 9*(x+y)^2 + 9*(x+y-z-t)^2 + 25*(z+t)^2 + 16*(z-t)^2 := by
      unfold form; grind
    refine ⟨by grind, ?_⟩
    intro h0
    have hx := zero_of_sq (show x^2 = 0 by grind)
    have hy := zero_of_sq (show y^2 = 0 by grind)
    have hz := OrderedRing.sq_nonneg (a:=z)
    have ht := OrderedRing.sq_nonneg (a:=t)
    refine ⟨hx,hy,zero_of_sq ?_,zero_of_sq ?_⟩ <;> grind (splits := 12)
  · intro x y z t
    have ha := OrderedRing.sq_nonneg (a:=x)
    have hb := OrderedRing.sq_nonneg (a:=y)
    have hc := OrderedRing.sq_nonneg (a:=x+y)
    have hd := OrderedRing.sq_nonneg (a:=x+y-z-t)
    have he := OrderedRing.sq_nonneg (a:=z+t)
    have hf := OrderedRing.sq_nonneg (a:=z-t)
    have hq : 200 * form (7/10) (1/10) x y z t =
        122*x^2 + 2*y^2 + 9*(x+y)^2 + 9*(x+y-z-t)^2 + 10*(z+t)^2 + (z-t)^2 := by
      unfold form; grind
    refine ⟨by grind, ?_⟩
    intro h0
    have hx := zero_of_sq (show x^2 = 0 by grind)
    have hy := zero_of_sq (show y^2 = 0 by grind)
    have hz := OrderedRing.sq_nonneg (a:=z)
    have ht := OrderedRing.sq_nonneg (a:=t)
    refine ⟨hx,hy,zero_of_sq ?_,zero_of_sq ?_⟩ <;> grind (splits := 12)

/-- Absolute rates 0.34, 0.205, 0.205 and block-cost optimum 0.09 are
identical. The diagonal (0.70, 0.10, 0.10, 0.10) fails on {2,3,4}. -/
theorem same_rates :
    let a := (18/100:R)
    let b := (-9/100:R)
    let fine := (1/4:R)
    let p := (7/10:R)
    let q := (1/10:R)
    (fine+fine+fine+fine=1 ∧ p+q+q+q=1) ∧
    positiveDefinite fine fine ∧ positiveDefinite p q ∧
    binary fine fine fine fine a b b b b a ∧
    singles p q q q a b b b b a ∧ ¬binary p q q q a b b b b a ∧
    rate a = 34/100 ∧ rate b = 205/1000 ∧ triangles a b b ∧
    peak a b b / 2 = 9/100 ∧
    capacities fine fine fine fine a b b b b a ∧
    ¬ capacities p q q q a b b b b a ∧
    mag b + mag b + mag a - (q+q+q) = 6/100 := by
  dsimp only
  have ha : mag (18/100:R) = 18/100 := by unfold mag; split <;> grind
  have hb : mag (-9/100:R) = 9/100 := by unfold mag; split <;> grind
  obtain ⟨h₁,h₂⟩ := positive_examples (R:=R)
  have h₃ : binary (1/4:R) (1/4) (1/4) (1/4) (18/100)
      (-9/100) (-9/100) (-9/100) (-9/100) (18/100) := by
    unfold binary test; grind
  refine ⟨by grind, h₁, h₂, h₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold singles test; grind
  · intro h
    have he := (eliminate (by grind) (by grind) (by grind) (by grind) h).2.2.2.2.1
    grind
  · unfold rate; grind
  · unfold rate; grind
  · unfold triangles rate; grind
  · have aux : larger (18/100:R) (9/100) = 18/100 := by unfold larger; split <;> grind
    rw [peak,ha,hb,aux,aux]
    grind
  · rw [capacities,pairs,ha,hb]; grind (splits := 20)
  · intro h
    have he := h.2.2.1
    rw [ha,hb] at he
    grind
  · rw [ha,hb]; grind

/-! For the seven-comparison case we can allocate the edge coefficients
without a general flow theorem. Assign the signed part 2*p*a to the endpoint
of mass p on an edge of coefficient a. The unused mass can stay at the vertex.
This construction describes signed allocations, not the transition kernels. -/

def edgeSplit (p q a : R) : Prop := 2*p*a + 2*q*a = a

def rowFits (p a b c : R) : Prop := mag (2*p*a) + mag (2*p*b) + mag (2*p*c) ≤ p

private theorem row_fits {p a b c : R} (hp : 0 < p)
    (hz : a+b+c = 0) (h : 4*peak a b c ≤ 1) :
    rowFits p a b c := by
  have mul (x : R) : mag (2*p*x) = 2*p * mag x := by
    by_cases hx : 0 ≤ x
    · have ha := OrderedRing.mul_nonneg (show 0 ≤ 2*p by grind) hx
      unfold mag; grind
    · have ha := OrderedRing.mul_neg_of_neg_of_pos (show x < 0 by grind)
        (show 0 < 2*p by grind)
      have hb : 2*p*x < 0 := by grind
      unfold mag; grind
  have hm := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ p by grind)
  have he := congrArg (fun v => 2*p*v) (demand a b c hz)
  dsimp only at he
  rw [rowFits,mul,mul,mul]
  grind

theorem signed_allocation {p q r s a b c d e f : R}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hone : p+q+r+s = 1) (h : binary p q r s a b c d e f)
    (G : psd p q r s a b c d e f) (htri : triangles a b c) :
    (edgeSplit p q a ∧ edgeSplit p r b ∧ edgeSplit p s c ∧
     edgeSplit q r d ∧ edgeSplit q s e ∧ edgeSplit r s f) ∧
    rowFits p a b c ∧ rowFits q a d e ∧ rowFits r b d f ∧ rowFits s c e f := by
  have hm := (binary_criterion hp hq hr hs hone h G).2.2.mp htri
  obtain ⟨hf, he, hd, hz, ha, hb, hc⟩ := eliminate hp hq hr hs h
  subst f e d
  have split (x y u : R) (hu : u = 0 ∨ 2*(x+y) = 1) : edgeSplit x y u := by
    unfold edgeSplit
    grind
  have hq' := row_fits hq hz hm
  have hr' := row_fits hr hz hm
  have hs' := row_fits hs hz hm
  refine ⟨⟨split _ _ _ ha, split _ _ _ hb, split _ _ _ hc, split _ _ _ (by grind),
           split _ _ _ (by grind), split _ _ _ (by grind)⟩,row_fits hp hz hm,?_⟩
  unfold rowFits at hq' hr' hs' ⊢
  grind

#print axioms opposite
#print axioms matching_rates
#print axioms rate_identity
#print axioms demand
#print axioms gram_pairs
#print axioms gram_floor
#print axioms triangles_iff_ceiling
#print axioms triangles_iff_peak
#print axioms capacity_formula
#print axioms singles_criterion
#print axioms singles_small_max
#print axioms binary_criterion
#print axioms nonuniform
#print axioms budget_iff
#print axioms budget_minimum
#print axioms binary_eighth
#print axioms example_gram
#print axioms positive_examples
#print axioms same_rates
#print axioms signed_allocation
end RateCriterion
