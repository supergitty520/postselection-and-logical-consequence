import RateCriterion

/-!
# Sequential probes on four paths

For a finite hidden space, only the singleton two-block identities are
needed for the lower bound on the fine kernel. The input/output law for
each probe is an explicit hypothesis, separating the finite argument
from the operator calculation producing these rates.
-/

namespace Sequential
open Std Lean.Grind FourBounds RateCriterion

variable {H : Type} {R : Type u} [Field R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

open Classical in
/-- We list only those conditions on the four singleton kernels `K`,
complementary kernels `L` and sign gates `U` used in the argument.
In particular no equalities involving three-block kernels are assumed. -/
structure Kernels (H : Type) (R : Type u) [Field R] [LE R] where
  states : List H
  exhaustive : ∀ x, x ∈ states
  distinct : states.Nodup
  path : H → Fin 4
  K : Fin 4 → H → H → R
  L : Fin 4 → H → H → R
  U : Fin 4 → H → H → R
  Kpos : ∀ i x y, 0 ≤ K i x y
  Upos : ∀ i x y, 0 ≤ U i x y
  excluded : ∀ x y, L (path x) x y = 0
  mixture : ∀ i x y, 2 * (K i x y + L i x y) =
    (if x = y then (1 : R) else 0) + U i x y

/-- Sum of four selective kernels. -/
def fine (m : Kernels H R) (x y : H) : R :=
  m.K 0 x y + m.K 1 x y + m.K 2 x y + m.K 3 x y

theorem diagonal (m : Kernels H R) (x : H) : 1 ≤ 2 * fine m x x := by
  have h := m.mixture (m.path x) x x
  have hU := m.Upos (m.path x) x x
  have hL := m.excluded x x
  have h₀ := m.Kpos 0 x x
  have h₁ := m.Kpos 1 x x
  have h₂ := m.Kpos 2 x x
  have h₃ := m.Kpos 3 x x
  have hx : m.path x = 0 ∨ m.path x = 1 ∨ m.path x = 2 ∨ m.path x = 3 := by omega
  unfold fine
  grind

def integral (xs : List H) (μ f : H → R) : R := (xs.map fun x => μ x * f x).sum

private theorem nonneg_integral (xs : List H) {μ f : H → R}
    (hμ : ∀ x, 0 ≤ μ x) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ integral xs μ f := by
  induction xs with
  | nil => simp [integral]
  | cons x xs ih =>
    have := OrderedRing.mul_nonneg (hμ x) (hf x)
    simp only [integral, List.map_cons, List.sum_cons] at ih ⊢
    grind

private theorem lower_term (xs : List H) {μ f : H → R}
    (hμ : ∀ x, 0 ≤ μ x) (hf : ∀ x, 0 ≤ f x) (x : H) (hx : x ∈ xs) :
    μ x * f x ≤ integral xs μ f := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    have hn := nonneg_integral ys hμ hf
    have hy := OrderedRing.mul_nonneg (hμ y) (hf y)
    rcases List.mem_cons.mp hx with he | hm
    · subst y
      simp only [integral, List.map_cons, List.sum_cons] at hn ⊢
      grind
    · have := ih hm
      simp only [integral, List.map_cons, List.sum_cons] at this ⊢
      grind

def afterFine (m : Kernels H R) (f : H → R) (x : H) : R :=
  integral m.states (fine m x) f

theorem dominates (m : Kernels H R) (f : H → R) (hf : ∀ y, 0 ≤ f y) (x : H) :
    f x ≤ 2 * afterFine m f x := by
  have hpos (y : H) : 0 ≤ fine m x y := by
    have h₀ := m.Kpos 0 x y
    have h₁ := m.Kpos 1 x y
    have h₂ := m.Kpos 2 x y
    have h₃ := m.Kpos 3 x y
    unfold fine
    grind
  have := lower_term m.states hpos hf x (m.exhaustive x)
  have h := OrderedRing.mul_le_mul_of_nonneg_right (diagonal m x) (hf x)
  unfold afterFine
  grind

theorem integrated (m : Kernels H R) (μ f : H → R) (hμ : ∀ x, 0 ≤ μ x)
    (hf : ∀ x, 0 ≤ f x) (xs : List H) :
    integral xs μ f ≤ 2 * integral xs μ (afterFine m f) := by
  induction xs with
  | nil => simp [integral]; grind
  | cons x xs ih =>
    have := OrderedRing.mul_le_mul_of_nonneg_left (dominates m f hf x) (hμ x)
    simp only [integral, List.map_cons, List.sum_cons] at ih ⊢
    grind

/-- For a fixed retained set and sign pattern, μ is the retained
unnormalized measure and f the signed experiment's success response.
The two rates (direct and with an intervening fine test) must use
the very same μ and f. -/
def Probe (m : Kernels H R) (mass interference : R) : Prop :=
  ∃ μ f : H → R, (∀ x, 0 ≤ μ x) ∧ (∀ x, 0 ≤ f x) ∧
    integral m.states μ f = (mass + interference)/4 ∧
    integral m.states μ (afterFine m f) = mass/4

theorem probe_bound {m : Kernels H R} {t g : R} (h : Probe m t g) :
    -t ≤ g ∧ g ≤ t := by
  obtain ⟨μ, f, hμ, hf, hr, hd⟩ := h
  have := integrated m μ f hμ hf m.states
  have := nonneg_integral m.states hμ hf
  grind

def three (m : Kernels H R) (t x y z : R) :=
  Probe m t x ∧ Probe m t y ∧ Probe m t z

/-- The full set and the triples missing 1, 2, 3 and 4 in that order.
Within each row the signs are ++--, +-+- and +--+. Edges are ordered
12, 13, 14, 23, 24, 34 as in FourBounds. No opposite-edge equality
is built into these input rates. -/
def fifteen (m : Kernels H R) (p q r s a b c d e f : R) :=
  three m (p+q+r+s) (a-b-c-d-e+f) (-a+b-c-d+e-f) (-a-b+c+d-e-f) ∧
  three m (q+r+s) (-d-e+f) (-d+e-f) (d-e-f) ∧
  three m (p+r+s) (-b-c+f) (b-c-f) (-b+c-f) ∧
  three m (p+q+s) (a-c-e) (-a-c+e) (-a+c-e) ∧
  three m (p+q+r) (a-b-d) (-a+b-d) (-a-b+d)

private theorem peak_upper {a b c z : R} (ha : -z ≤ a ∧ a ≤ z)
    (hb : -z ≤ b ∧ b ≤ z) (hc : -z ≤ c ∧ c ≤ z) : peak a b c ≤ z := by
  unfold peak larger mag
  grind

private theorem triple_upper {m : Kernels H R} {t a b c : R}
    (ht : three m t (2*a) (2*b) (2*c)) :
    2*peak a b c ≤ t := by
  obtain ⟨ha,hb,hc⟩ := ht
  have h₁ := probe_bound ha
  have h₂ := probe_bound hb
  have h₃ := probe_bound hc
  have h : peak a b c ≤ t/2 := peak_upper (by grind) (by grind) (by grind)
  grind

/-- Finite sequential necessity using only the singleton kernel identities.
The fine-cell positivity comes from the four-path measurement hypotheses. -/
theorem necessary {m : Kernels H R} {p q r s a b c d e f : R}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hone : p+q+r+s = 1) (h : singles p q r s a b c d e f)
    (seq : fifteen m p q r s a b c d e f) :
    4*peak a b c ≤ 1 ∧ 2*peak a b c ≤ 1-largest p q r s := by
  obtain ⟨hf,he,hd,hz⟩ := opposite hp hq hr hs h
  subst f e d
  obtain ⟨hl,ht₁,ht₂,ht₃,ht₄⟩ := seq
  rw [hone, show a-b-c-c-b+a = 4*a by grind,
    show -a+b-c-c+b-a = 4*b by grind,
    show -a-b+c+c-b-a = 4*c by grind] at hl
  rw [show -c-b+a = 2*a by grind, show -c+b-a = 2*b by grind,
    show c-b-a = 2*c by grind] at ht₁
  rw [show -b-c+a = 2*a by grind, show b-c-a = 2*b by grind,
    show -b+c-a = 2*c by grind] at ht₂
  rw [show a-c-b = 2*a by grind, show -a-c+b = 2*b by grind,
    show -a+c-b = 2*c by grind] at ht₃
  rw [show a-b-c = 2*a by grind, show -a+b-c = 2*b by grind,
    show -a-b+c = 2*c by grind] at ht₄
  have h₁ := triple_upper ht₁
  have h₂ := triple_upper ht₂
  have h₃ := triple_upper ht₃
  have h₄ := triple_upper ht₄
  constructor
  · obtain ⟨ha,hb,hc⟩ := hl
    have ga := probe_bound ha
    have gb := probe_bound hb
    have gc := probe_bound hc
    have hmul : peak a b c ≤ 1/4 := peak_upper (by grind) (by grind) (by grind)
    grind
  · unfold largest larger
    grind

/-- Connecting sequential necessity to the original capacity inequalities
needs positivity only for the six pair capacities. -/
theorem subset_capacities {m : Kernels H R} {p q r s a b c d e f : R}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hone : p+q+r+s = 1) (h : singles p q r s a b c d e f)
    (seq : fifteen m p q r s a b c d e f) (G : psd p q r s a b c d e f) :
    capacities p q r s a b c d e f := by
  have lim := necessary hp hq hr hs hone h seq
  obtain ⟨hf,he,hd,hz⟩ := opposite hp hq hr hs h
  subst f e d
  exact (capacity_formula hp hq hr hs hone hz (gram_pairs G)).mpr lim

/-!
## Separating single steps from sequences

An explicit rational model for the uniform example. A block or a sign
pattern is a four-bit mask, with the least significant bit on path 1.
The hidden sign history has three bits since a global sign is immaterial.
The initial state is uniform on the four paths with history zero.
-/

/-- Choose the representative whose fourth sign is positive. -/
def label (b : BitVec 4) : BitVec 3 :=
  BitVec.ofNat 3 (if b.getLsb 3 then (~~~b).toNat else b.toNat)

theorem complement_label (b : BitVec 4) : label (~~~b) = label b := by
  revert b
  decide

theorem label_product (b c : BitVec 4) :
    label (b ^^^ c) = label b ^^^ label c := by
  revert b c
  decide

def response (h : BitVec 3) : Rat :=
  if h = 3 then 3/4 else if h = 5 ∨ h = 6 then 0 else 1/4

theorem response_valid : ∀ h : BitVec 3, 0 ≤ response h ∧ response h ≤ 1 := by
  decide +kernel

/-- The dual action of a selective branch at a fixed path i. -/
def select (i : Fin 4) (b : BitVec 4) (f : BitVec 3 → Rat) (h : BitVec 3) : Rat :=
  if b.getLsb i then (f h + f (h ^^^ label b))/2 else 0

theorem select_positive (i : Fin 4) (b : BitVec 4) (f : BitVec 3 → Rat)
    (hf : ∀ h, 0 ≤ f h) (h : BitVec 3) : 0 ≤ select i b f h := by
  have ha := hf h
  have hb := hf (h ^^^ label b)
  unfold select
  split <;> grind

theorem select_mass (i : Fin 4) (b : BitVec 4) (h : BitVec 3) :
    select i b (fun _ => 1) h = if b.getLsb i then 1 else 0 := by
  unfold select
  split <;> grind

theorem whole (i : Fin 4) (h : BitVec 3) (f : BitVec 3 → Rat) :
    select i 15 f h = f h := by
  have hbit : (15 : BitVec 4).getLsb i = true := by revert i; decide
  have hid : label 15 = 0 := by decide
  have hz : h ^^^ 0 = h := by revert h; decide
  simp only [select, hbit, hid, if_true, hz]
  grind

theorem two_block (i : Fin 4) (b : BitVec 4) (f : BitVec 3 → Rat) (h : BitVec 3) :
    2 * (select i b f h + select i (~~~b) f h) = f h + f (h ^^^ label b) := by
  have hbit : (~~~b).getLsb i = !b.getLsb i := by
    revert i b
    decide
  simp only [select, hbit, complement_label]
  cases b.getLsb i <;> simp <;> grind

def mean (f : Fin 4 → Rat) := (f 0 + f 1 + f 2 + f 3)/4

def entry (b signs : BitVec 4) (i : Fin 4) : Rat :=
  if b.getLsb i then (if signs.getLsb i then -1 else 1) else 0

/-- The Born joint weight of a block and a subsequent sign gate,
computed from the Gram matrix with u=1/2 and v=w=-1/4. -/
def target (b signs : BitVec 4) : Rat :=
  let x := entry b signs 0 + entry b signs 1
  let y := entry b signs 2 + entry b signs 3
  (x*x + y*y - x*y)/16

theorem each_sign_gate : ∀ b : BitVec 4, response (label b) = target 15 b := by
  decide +kernel

/-- Sign-gate sequences multiply by bitwise exclusive-or, with the
hidden history storing their product modulo the common sign. -/
theorem each_sign_sequence (gs : List (BitVec 4)) :
    response (gs.foldr (fun b h => label b ^^^ h) 0) =
    target 15 (gs.foldr (fun b t => b ^^^ t) 0) := by
  have rep : gs.foldr (fun b h => label b ^^^ h) 0 =
      label (gs.foldr (fun b t => b ^^^ t) 0) := by
    induction gs with
    | nil => rfl
    | cons b gs ih => simp only [List.foldr_cons, ih, label_product]
  rw [rep, each_sign_gate]

theorem each_single_step : ∀ b : BitVec 4,
    mean (fun i => select i b response 0) = target b 0 := by
  decide +kernel

theorem composite_gap :
    mean (fun i => select i 1 (fun h => response (h ^^^ label 3)) 0) = 1/8 ∧
    mean (fun i => select i 1 response (label 3)) = 1/8 ∧
    target 1 3 = 1/16 ∧
    mean (fun i => select i 1 (fun h => response (h ^^^ label 3)) 0) ≠ target 1 3 := by
  decide +kernel

theorem violates_both_tests :
    ¬ (4 * peak (1/2 : R) (-1/4) (-1/4) ≤ 1) ∧
    ¬ (2 * peak (1/2 : R) (-1/4) (-1/4) ≤ 1 - largest (1/4) (1/4) (1/4) (1/4)) := by
  have a : mag (1/2 : R) = 1/2 := by unfold mag; split <;> grind
  have b : mag (-1/4 : R) = 1/4 := by unfold mag; split <;> grind
  have c : larger (1/2 : R) (1/4) = 1/2 := by unfold larger; split <;> grind
  have d : larger (1/4 : R) (1/4) = 1/4 := by unfold larger; split <;> grind
  simp only [peak, largest, a, b, c, d]
  grind

/-- The four-path example cannot have even a finite model for the
fifteen pairs of signed rates under the singleton kernel identities. -/
theorem no_finite_extension (m : Kernels H R) :
    ¬ fifteen m (1/4) (1/4) (1/4) (1/4) (1/2) (-1/4) (-1/4) (-1/4) (-1/4) (1/2) := by
  intro h
  obtain ⟨ha,hb,hc,hd,_⟩ := witnessBinary (R := R)
  have pos : (0 : R) < 1/4 := by grind
  have hl := necessary pos pos pos pos (by grind) ⟨ha,hb,hc,hd⟩ h
  exact (violates_both_tests (R := R)).1 hl.1

/-- Composing two projections already separates the models. Both orders
select the intersection in the Born calculation. Masks 1 and 3 represent
the singleton {1} and the pair {1,2}. -/
theorem projection_gap :
    mean (fun i => select i 1 (select i 3 response) 0) = 3/32 ∧
    mean (fun i => select i 3 (select i 1 response) 0) = 3/32 ∧
    target (1 &&& 3) 0 = 1/16 ∧ target (3 &&& 1) 0 = 1/16 ∧
    mean (fun i => select i 1 (select i 3 response) 0) ≠ target (1 &&& 3) 0 := by
  decide +kernel

/-- Evaluate the two sides of the three-block identity for 1|2|34
on the success response at path 1 and the initial sign history. -/
theorem three_block_gap :
    let K := fun b => select 0 b response 0
    let D := fun b => K b + K (~~~b)
    let lhs := D 1 + D 2 + D 12
    let rhs := 2 * (K 1 + K 2 + K 12) + response 0
    lhs = 1 ∧ rhs = 3/4 ∧ lhs ≠ rhs := by
  decide +kernel

end Sequential
