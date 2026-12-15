import HiddenModel
import Schur

/-!
# Two-sided capacities for a fixed terminal effect

Here w denotes a joint weight, not the ratio conditioned on success. The
finite-row argument applies the same binary-mixture bound to both responses.
The construction below checks the local two-state kernel after a signed
allocation has been obtained. No matrix representation theorem is assumed.
-/

namespace DualCapacity
open Std Lean.Grind HiddenModel
noncomputable section
open Classical
variable {R I : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {peers : List I}

/-- A success row as in HiddenModel, with the upper bound from the
binary-mixture identity applied to the complementary response. -/
structure Trial (R I : Type) [Field R] [LE R] (peers : List I) where
  ok : Row R I peers
  upper : ∀ U : List I, U ⊆ peers → U.Nodup → 2 * ok.K U ≤ 1 + ok.K []

def failRow (x : Trial R I peers) : Row R I peers where
  weight := x.ok.weight
  weight_nonneg := x.ok.weight_nonneg
  K := fun s => 1 - x.ok.K s
  half := by
    intro s hs hn
    have := x.upper s hs hn
    grind
  tri := by
    intro j s hs hn
    have := x.ok.tri j s hs hn
    grind

def cap (m w : R) : R := if w ≤ m - w then w else m - w

theorem cap_iff {x m w : R} : x ≤ cap m w ↔ x ≤ w ∧ x ≤ m - w := by
  unfold cap
  grind

theorem complementary_row (x : Trial R I peers) (hn : peers.Nodup) :
    amount peers (fun j => mag (delta x.ok j)) ≤ cap 1 (x.ok.K peers) := by
  apply cap_iff.mpr
  refine ⟨row_budget x.ok hn, ?_⟩
  have he : ∀ j, mag (delta (failRow x) j) = mag (delta x.ok j) := by
    intro j
    unfold delta failRow mag
    grind
  have h := row_budget (failRow x) hn
  simp only [he] at h
  exact h

def pathMass (xs : List (Trial R I peers)) := amount xs (fun x => x.ok.weight)
def successRows (xs : List (Trial R I peers)) := xs.map Trial.ok

private theorem splitMass (xs : List (Trial R I peers)) (s : List I) :
    amount (xs.map failRow) (fun x => x.weight * x.K s) =
      pathMass xs - amount (successRows xs) (fun x => x.weight * x.K s) := by
  induction xs with
  | nil => simp [pathMass, successRows, amount]; grind
  | cons x xs ih =>
    simp only [pathMass, successRows, amount, List.map_cons, List.sum_cons, failRow] at ih ⊢
    grind

theorem complementary_budget (xs : List (Trial R I peers)) (hn : peers.Nodup) :
    amount peers (fun j => mag (side (successRows xs) j - solo (successRows xs))) ≤
      cap (pathMass xs) (solo (successRows xs)) := by
  apply cap_iff.mpr
  refine ⟨combined_budget (successRows xs) hn, ?_⟩
  have he : ∀ j, mag (side (xs.map failRow) j - solo (xs.map failRow)) =
      mag (side (successRows xs) j - solo (successRows xs)) := by
    intro j
    unfold side solo
    rw [splitMass, splitMass]
    unfold mag
    grind
  have h := combined_budget (xs.map failRow) hn
  simp only [he] at h
  unfold solo at h
  rw [splitMass] at h
  exact h

/-- Both sides count unordered edges twice. Each vertex is charged the smaller
of its own success and failure masses before summation over the subset. -/
theorem graph_capacity_both (nodes : List I) (hn : nodes.Nodup)
    (trials : ∀ i : I, List (Trial R I (others nodes i)))
    (s : List I) (hs : s.Sublist nodes) :
    amount s (fun i => amount s (fun j =>
      mag (gap nodes (fun k => successRows (trials k)) i j))) ≤
      2 * amount s (fun i => cap (pathMass (trials i)) (solo (successRows (trials i)))) := by
  let rows := fun i => successRows (trials i)
  let f := fun i j => mag (arrow nodes rows i j)
  have hrow : ∀ i ∈ s, amount s (f i) ≤ cap (pathMass (trials i)) (solo (rows i)) := by
    intro i _
    unfold f arrow
    rw [sum_off_diagonal]
    have hn' : (others nodes i).Nodup := List.Sublist.nodup List.filter_sublist hn
    have hsub : (others s i).Sublist (others nodes i) := hs.filter _
    exact Std.le_trans (amount_mag_sub _ hsub) (complementary_budget (trials i) hn')
  have htotal := amount_le s _ _ hrow
  have hboth : ∀ i ∈ s, amount s (fun j => mag (gap nodes rows i j)) ≤
      amount s (f i) + amount s (fun j => f j i) := by
    intro i _
    rw [← amount_add]
    exact amount_le s _ _ (fun j _ => mag_add _ _)
  apply Std.le_trans (amount_le s _ _ hboth)
  rw [amount_add]
  have ht := amount_flip s s f
  grind

/-- Per-unit-mass radius h of the two responses. -/
def radius (q : R) : R := cap 1 q

theorem admissible (q : R) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 ≤ radius q ∧ 0 ≤ q + radius q ∧ q + radius q ≤ 1 ∧
    0 ≤ q - radius q ∧ q - radius q ≤ 1 := by
  unfold radius cap
  grind

theorem mass_radius (m q : R) (hm : 0 ≤ m) : cap m (m*q) = m * radius q := by
  have h₁ : q ≤ 1-q → m*q ≤ m*(1-q) :=
    fun h => OrderedRing.mul_le_mul_of_nonneg_left h hm
  have h₂ : 1-q ≤ q → m*(1-q) ≤ m*q :=
    fun h => OrderedRing.mul_le_mul_of_nonneg_left h hm
  have eq : m * (1-q) = m - m*q := by grind
  unfold radius cap
  split <;> split <;> grind

def initial (b e h : R) : Schur.Pair R := ⟨(b + e/h)/2, (b - e/h)/2⟩
def response (q h : R) (p : Schur.Pair R) : R := (q+h)*p.plus + (q-h)*p.minus

theorem initial_valid (b e h : R) (hh : 0 < h) (he : mag e ≤ b*h) :
    (initial b e h).valid ∧ (initial b e h).mass = b := by
  have eq : h * (e / h) = e := by grind
  have upper : e / h ≤ b := by
    apply Classical.byContradiction
    intro bad
    have p := OrderedRing.mul_pos hh (show 0 < e/h - b by grind)
    unfold mag at he
    grind
  have lower : -b ≤ e / h := by
    apply Classical.byContradiction
    intro bad
    have p := OrderedRing.mul_pos hh (show 0 < -b - e/h by grind)
    unfold mag at he
    grind
  simp only [Schur.Pair.valid, Schur.Pair.mass, initial]
  grind

theorem response_bounds (q h : R) (p : Schur.Pair R) (hp : p.valid)
    (a : 0 ≤ q+h) (b : q+h ≤ 1) (c : 0 ≤ q-h) (d : q-h ≤ 1) :
    0 ≤ response q h p ∧ response q h p ≤ p.mass := by
  have u := OrderedRing.mul_nonneg a hp.1
  have v := OrderedRing.mul_nonneg c hp.2
  have w := OrderedRing.mul_le_mul_of_nonneg_right b hp.1
  have z := OrderedRing.mul_le_mul_of_nonneg_right d hp.2
  unfold response Schur.Pair.mass
  grind

theorem signed_output (q h b e m x : R) (hh : 0 < h) :
    response q h (Schur.act m x (initial b e h)) = q*b*m + e*x := by
  have eq : h * (e / h) = e := by grind
  simp only [response, Schur.act, initial]
  grind

/-- An arbitrary oriented-edge component, including both outcome weights. -/
theorem component (q b e m x : R) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hh : 0 < radius q) (he : mag e ≤ b * radius q) (hl : Schur.allowed m x) :
    let start := initial b e (radius q)
    let out := Schur.act m x start
    start.valid ∧ start.mass = b ∧ out.valid ∧ out.mass = m*b ∧ out.mass ≤ b ∧
    response q (radius q) out = q*b*m + e*x ∧
    0 ≤ response q (radius q) out ∧ response q (radius q) out ≤ out.mass := by
  obtain ⟨_,a,b',c,d⟩ := admissible q hq hq'
  obtain ⟨hin,hm⟩ := initial_valid b e _ hh he
  obtain ⟨hout,hs⟩ := Schur.substochastic m x _ hl hin
  rw [hm] at hs
  refine ⟨hin,hm,hout,?_,hs,signed_output _ _ _ _ _ _ hh,response_bounds _ _ _ hout a b' c d⟩
  rw [Schur.mass,hm]

/-- A vertex with zero capacity cannot supply any nonzero share. -/
theorem zero_capacity (js : List I) (e : I → R)
    (hedge : amount js (fun j => mag (e j)) ≤ 0) :
    ∀ j ∈ js, e j = 0 := by
  intro j hj
  have sub : [j].Sublist js := List.singleton_sublist.mpr hj
  have h := amount_mag_sub e sub
  simp only [amount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h hedge
  have le : mag (e j) ≤ 0 := by grind
  unfold mag at le
  grind

/-- All allocated shares can be represented using minimal component masses.
The unused mass stays on the vertex with constant response q. -/
def size (q e : R) : R := mag e / radius q

theorem sizes (js : List I) (q t : R) (e : I → R) (ht : 0 ≤ t)
    (hh : 0 < radius q)
    (hedge : amount js (fun j => mag (e j)) ≤ cap t (t*q)) :
    (∀ j, 0 ≤ size q (e j) ∧ mag (e j) = size q (e j) * radius q) ∧
    0 ≤ t - amount js (fun j => size q (e j)) := by
  have he (j : I) : radius q * size q (e j) = mag (e j) := by
    unfold size
    grind
  constructor
  · intro j
    have h := he j
    constructor
    · have hh' := Field.IsOrdered.inv_pos_iff.mpr hh
      have hmag := mag_nonneg (e j)
      have p := OrderedRing.mul_nonneg hmag (show 0 ≤ (radius q)⁻¹ by grind)
      unfold size
      grind
    · grind
  · rw [mass_radius _ _ ht] at hedge
    have sum : amount js (fun j => mag (e j)) =
        radius q * amount js (fun j => size q (e j)) := by
      rw [← amount_scale]
      simp only [he]
    rw [sum] at hedge
    apply Classical.byContradiction
    intro bad
    have hp := OrderedRing.mul_pos hh
      (show 0 < amount js (fun j => size q (e j)) - t by grind)
    grind

/-- Recombining all outgoing edge components and a diagonal slack state.
Here t is the path mass, m is L_ii and x j is L_ij. -/
theorem combine_row (js : List I) (q t m : R) (b e x : I → R)
    (hh : 0 < radius q) :
    let slack := t - amount js b
    let out := fun j => Schur.act m (x j) (initial (b j) (e j) (radius q))
    slack * m + amount js (fun j => (out j).mass) = t*m ∧
    slack * m * q + amount js (fun j => response q (radius q) (out j)) =
      t*q*m + amount js (fun j => e j * x j) := by
  dsimp only
  have massEq : ∀ j, (initial (b j) (e j) (radius q)).mass = b j := by
    intro j
    simp only [initial, Schur.Pair.mass]
    grind
  have eq : ∀ j, q * b j * m = (q*m) * b j := by intro j; grind
  simp only [Schur.mass, massEq, signed_output _ _ _ _ _ _ hh, eq]
  rw [amount_add,amount_scale,amount_scale]
  grind

/-- If the path is absent, q is arbitrary in [0,1]. Otherwise a vanishing
radius leaves only the slack state. In both cases the entire path mass t
can be assigned to the diagonal branch, without any divisions. -/
theorem zero_capacity_row (js : List I) (q t m : R) (e x : I → R)
    (ht : 0 ≤ t) (hq : 0 ≤ q) (hq' : q ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hz : t = 0 ∨ radius q = 0)
    (hedge : amount js (fun j => mag (e j)) ≤ cap t (t*q)) :
    (∀ j ∈ js, e j = 0) ∧
    0 ≤ t*m ∧ t*m ≤ t ∧ 0 ≤ t*m*q ∧ t*m*q ≤ t*m ∧
    t*m*q = t*q*m + amount js (fun j => e j * x j) ∧
    t*m*(1-q) = t*m - (t*q*m + amount js (fun j => e j * x j)) := by
  rw [mass_radius _ _ ht] at hedge
  have hcap : t * radius q = 0 := by
    rcases hz with ht0 | hr
    · rw [ht0]; grind
    · rw [hr]; grind
  rw [hcap] at hedge
  have he := zero_capacity js e hedge
  have hsum : ∀ s : List I, s ⊆ js → amount s (fun j => e j * x j) = 0 := by
    intro s
    induction s with
    | nil => intro _; simp [amount]
    | cons a s ih =>
      intro hs
      have ha := he a (hs (by simp))
      have hb := ih (fun _ h => hs (List.mem_cons_of_mem a h))
      simp only [amount, List.map_cons, List.sum_cons] at hb ⊢
      grind
  rw [hsum js (fun _ hj => hj)]
  have hn := OrderedRing.mul_nonneg ht hm
  have ht' := OrderedRing.mul_le_mul_of_nonneg_left hm' ht
  have hw := OrderedRing.mul_nonneg hn hq
  have hw' := OrderedRing.mul_le_mul_of_nonneg_left hq' hn
  grind

/-- The nonuniform three-path example in units of 1/507. All three pair
tests and the full test pass separately for success and failure. Taking
the smaller capacity at each vertex makes the full-set inequality fail. -/
theorem nonuniform_example :
    (36:R) ≤ 144+9 ∧ (48:R) ≤ 144+16 ∧ (12:R) ≤ 9+16 ∧
    (36+48+12:R) ≤ 144+9+16 ∧
    (36:R) ≤ (169-144)+(169-9) ∧ (48:R) ≤ (169-144)+(169-16) ∧
    (12:R) ≤ (169-9)+(169-16) ∧ (36+48+12:R) ≤ (169-144)+(169-9)+(169-16) ∧
    cap (169:R) 144 + cap 169 9 + cap 169 16 = 50 ∧
    cap (169:R) 144 + cap 169 9 + cap 169 16 < 36+48+12 := by
  unfold cap
  grind

end
end DualCapacity
