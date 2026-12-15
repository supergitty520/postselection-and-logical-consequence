import FamilySupport
import KernelGeometry

/-!
# From record laws to the subspace criterion

The Born identities for the two events are explicit hypotheses. The same
preparation factors must represent both. It is enough to check an effect
on every preparation's column span, since a linear map is zero on their
joint span exactly when it is zero on each. Coordinate lists should enumerate
each physical basis once to instantiate the finite matrix model.
-/
namespace RecordGeometry
open Std Lean.Grind FamilySupport KernelGeometry SupportLogic

variable {I J K T X U V W R : Type} [Field R]

/-- The supplied factor Y represents the event C for every preparation. -/
def represents (rows : List I) (cols : List J) (outs : List K)
    (states : T → Mat I J R) (Y : Mat K I R)
    (l : List X) (p : T → X → R) (C : X → Prop) : Prop :=
  ∀ t, tr rows (mm rows (mm cols (states t) (adj (states t)))
    (mm outs (adj Y) Y)) = (mass l (p t) C, 0)

/-- Every vector in each of the preparation spans is in the kernel of Y*Y. -/
def vanishes (rows : List I) (cols : List J) (outs : List K)
    (states : T → Mat I J R) (Y : Mat K I R) : Prop :=
  ∀ t v, inSpan cols (states t) v →
    ∀ i ∈ rows, applyMat rows (mm outs (adj Y) Y) v i = z

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {rows : List I} {cols : List J} {outs : List K}
  {states : T → Mat I J R} {l : List X} {p : T → X → R}

theorem excluded_iff {Y : Mat K I R} {C : X → Prop}
    (h : represents rows cols outs states Y l p C) :
    (∀ t, mass l (p t) C = 0) ↔ vanishes rows cols outs states Y := by
  unfold represents at h
  unfold vanishes
  apply forall_congr'
  intro t
  rw [← trace_zero_span rows cols outs (states t) Y, h t]
  simp [z]

/-- Equation (20), expressed on each preparation's column span. -/
theorem implication_iff {F G : Mat K I R} {A B : X → Prop}
    (hp : ∀ t i, i ∈ l → 0 ≤ p t i)
    (hA : represents rows cols outs states F l p A)
    (hC : represents rows cols outs states G l p (fun r => A r ∧ ¬ B r)) :
    valid l p A B ↔ ¬ vanishes rows cols outs states F ∧
      vanishes rows cols outs states G := by
  unfold valid
  rw [← excluded_iff hA, ← excluded_iff hC, family_positive hp,
      family_zero hp A, Classical.not_not]

/-- Comparison via two maps to a shared alphabet, on all its events. -/
theorem common_labels {m : List U} {q : V → U → R}
    (hp : ∀ t i, i ∈ l → 0 ≤ p t i)
    (hq : ∀ t i, i ∈ m → 0 ≤ q t i) (u : X → W) (v : U → W) :
    (∀ A B, valid l p (A ∘ u) (B ∘ u) ↔ valid m q (A ∘ v) (B ∘ v)) ↔
      image u (possible l p) = image v (possible m q) := by
  simp only [characterize hp, characterize hq, pullback, recover]

/-- The effect annihilates the single span of all preparation columns. -/
def killsJoint (rs : List I) (ks : List K) (Xf : T → Mat I J R)
    (Y : Mat K I R) : Prop :=
  ∀ v, inJointSpan Xf v → ∀ i, applyMat rs (mm ks (adj Y) Y) v i = z

/-- Equation (20) for an arbitrary family, with explicit basis enumeration
and the joint span. The two event effects must use the same preparations. -/
theorem joint_criterion (hr : IsBasisList rows) (hc : IsBasisList cols)
    (ho : IsBasisList outs) {F G : Mat K I R} {A B : X → Prop}
    (hp : ∀ t i, i ∈ l → 0 ≤ p t i)
    (hA : represents rows cols outs states F l p A)
    (hC : represents rows cols outs states G l p (fun r => A r ∧ ¬ B r)) :
    valid l p A B ↔ ¬ killsJoint rows outs states F ∧
      killsJoint rows outs states G := by
  have same (Y : Mat K I R) :
      killsJoint rows outs states Y ↔ vanishes rows cols outs states Y := by
    unfold killsJoint vanishes
    rw [← trace_zero_joint hr hc ho states Y]
    exact forall_congr' (fun t => trace_zero_span rows cols outs (states t) Y)
  rw [same F, same G, implication_iff hp hA hC]

/-- If conditioning is defined on every preparation, division by the
success weight preserves the premise and counterexample tests. This
assumes the two event masses already describe events within success. -/
theorem positive_normalization {s : T → R} (hs : ∀ t, 0 < s t)
    (A B : X → Prop) :
    valid l p A B ↔
      (∃ t, 0 < mass l (p t) A / s t) ∧
      (∀ t, mass l (p t) (fun i => A i ∧ ¬ B i) / s t = 0) := by
  have keep (t : T) (a : R) : (0 < a / s t ↔ 0 < a) ∧ (a / s t = 0 ↔ a = 0) := by
    have hi := Field.IsOrdered.inv_pos_iff.mpr (hs t)
    have ht := hs t
    have inv := Field.mul_inv_cancel (show s t ≠ 0 by grind)
    have ident : a * (s t)⁻¹ * s t = a := by
      calc
        _ = a * (s t * (s t)⁻¹) := by grind
        _ = a := by rw [inv]; grind
    have hp (h : 0 < a) := OrderedRing.mul_pos h hi
    have back (h : 0 < a * (s t)⁻¹) := OrderedRing.mul_pos h ht
    rw [Field.div_eq_mul_inv]
    grind
  unfold valid
  simp only [(keep _ _).1,(keep _ _).2]

/-- The conditional law on the original records, with zeros outside H.
All uses as a probability law require a positive denominator for every t. -/
noncomputable def conditioned (l : List X) (p : T → X → R) (H : X → Prop)
    (t : T) (i : X) : R := by
  classical
  exact if H i then p t i / mass l (p t) H else 0

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Conditioning each record and then summing is the joint event mass
divided by the success mass. -/
theorem conditioned_mass (H A : X → Prop) (t : T) :
    mass l (conditioned l p H t) A =
    mass l (p t) (fun i => A i ∧ H i) / mass l (p t) H := by
  classical
  suffices h : ∀ m : List X, mass m (conditioned l p H t) A =
      mass m (p t) (fun i => A i ∧ H i) / mass l (p t) H from h l
  intro m
  induction m with
  | nil => simp [mass, Field.div_eq_mul_inv]; grind
  | cons i m ih =>
    have step (f : X → R) (C : X → Prop) :
        mass (i :: m) f C = (if C i then f i else 0) + mass m f C := by
      simp only [mass, List.map_cons, List.sum_cons]
    rw [step, step, ih]
    by_cases ha : A i <;> by_cases hh : H i <;>
      simp [ha, hh, conditioned, Field.div_eq_mul_inv] <;> grind

/-- Both the premise and the counterevent are restricted to success. -/
theorem conditioned_valid {H : X → Prop} (hs : ∀ t, 0 < mass l (p t) H)
    (A B : X → Prop) :
    valid l (conditioned l p H) A B ↔ valid l p (fun i => A i ∧ H i) B := by
  rw [positive_normalization hs (fun i => A i ∧ H i) B]
  unfold valid
  have same : (fun i => (A i ∧ ¬ B i) ∧ H i) = (fun i => (A i ∧ H i) ∧ ¬ B i) := by
    funext i
    exact propext (and_right_comm)
  simp only [conditioned_mass, same]

/-- Conditional form of (20). Success and both joint event effects have
supplied Born representations. Require positive success separately for
each preparation, using the actual trace, not a test on the joint span. -/
theorem conditioned_criterion (hr : IsBasisList rows) (hc : IsBasisList cols)
    (ho : IsBasisList outs) {D F G : Mat K I R} {H A B : X → Prop}
    (hp : ∀ t i, i ∈ l → 0 ≤ p t i)
    (hH : represents rows cols outs states D l p H)
    (hs : ∀ t, 0 < (tr rows (mm rows (mm cols (states t) (adj (states t)))
      (mm outs (adj D) D))).1)
    (hA : represents rows cols outs states F l p (fun i => A i ∧ H i))
    (hC : represents rows cols outs states G l p (fun i => (A i ∧ H i) ∧ ¬ B i)) :
    valid l (conditioned l p H) A B ↔ ¬ killsJoint rows outs states F ∧
      killsJoint rows outs states G := by
  have pos (t : T) : 0 < mass l (p t) H := by
    have h := hs t
    rw [hH t] at h
    exact h
  rw [conditioned_valid pos]
  exact joint_criterion hr hc ho hp hA hC

end RecordGeometry
