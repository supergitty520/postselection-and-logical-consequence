import SupportLogic

/-!
# Effective implications on a family of preparations

The outcome list is finite. The preparation index can be arbitrary. All results
are about the given nonnegative weights. No assumption about changes to
fundamental logic enters the proofs. In particular, an impossible premise
does not give an operational implication, even to itself.
-/

namespace FamilySupport
open Std Lean.Grind SupportLogic

variable {X Y I J R : Type}

/-- Implication on a possible set of records, with a nonempty premise. -/
def onSupport (S A B : X → Prop) : Prop :=
  (∃ i, S i ∧ A i) ∧ ∀ i, S i → A i → B i

/-- Restrict an event to the records in S. -/
def restrict (S A : X → Prop) : Subtype S → Prop := fun i => A i.val

/-- Restriction identifies precisely the events that agree on S. -/
theorem restrict_eq (S A B : X → Prop) :
    restrict S A = restrict S B ↔ ∀ i, S i → (A i ↔ B i) := by
  constructor
  · intro h i hi
    exact Iff.of_eq (congrFun h ⟨i, hi⟩)
  · intro h
    exact funext fun i => propext (h i.val i.property)

/-- Every predicate on the supported records extends to the ambient list's type. -/
theorem restrict_onto (S : X → Prop) (C : Subtype S → Prop) :
    ∃ A, restrict S A = C := by
  refine ⟨fun i => ∃ h : S i, C ⟨i,h⟩, ?_⟩
  funext i
  exact propext ⟨fun ⟨_,h⟩ => h, fun h => ⟨i.property,h⟩⟩

/-- The induced operations on restrictions are ordinary intersection and complement. -/
theorem restrict_operations (S A B : X → Prop) :
    restrict S (fun i => A i ∧ B i) = (fun i => restrict S A i ∧ restrict S B i) ∧
    restrict S (fun i => ¬ A i) = (fun i => ¬ restrict S A i) :=
  ⟨rfl,rfl⟩

/-- Relabelled support. No assumption that the original support is full. -/
def image (f : X → Y) (S : X → Prop) (j : Y) : Prop :=
  ∃ i, S i ∧ f i = j

theorem pullback (f : X → Y) (S : X → Prop) (A B : Y → Prop) :
    onSupport S (A ∘ f) (B ∘ f) ↔ onSupport (image f S) A B := by
  constructor
  · rintro ⟨⟨i, hi, ha⟩, h⟩
    refine ⟨⟨f i, ⟨i, hi, rfl⟩, ha⟩, ?_⟩
    rintro _ ⟨j,hj,rfl⟩
    exact h j hj
  · rintro ⟨⟨_,⟨i, hi, rfl⟩, ha⟩, h⟩
    exact ⟨⟨i,hi,ha⟩, fun j hj => h (f j) ⟨j,hj,rfl⟩⟩

/-- Unrestricted singleton predicates recover the support from all implications. -/
theorem recover (S T : X → Prop) :
    (∀ A B, onSupport S A B ↔ onSupport T A B) ↔ S = T := by
  constructor
  · intro h
    funext x
    have k := h (fun i => i = x) (fun i => i = x)
    simpa [onSupport] using (propext k)
  · rintro rfl A B
    exact Iff.rfl

variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The union of the supports over all allowed preparations. -/
def possible (l : List X) (p : I → X → R) (i : X) : Prop :=
  i ∈ l ∧ ∃ x, 0 < p x i

/-- One preparation must witness the premise, but none may allow a counterevent. -/
def valid (l : List X) (p : I → X → R) (A B : X → Prop) : Prop :=
  (∃ x, 0 < mass l (p x) A) ∧ ∀ x, mass l (p x) (fun i => A i ∧ ¬ B i) = 0

theorem family_zero {l : List X} {p : I → X → R}
    (hp : ∀ x i, i ∈ l → 0 ≤ p x i) (C : X → Prop) :
    (∀ x, mass l (p x) C = 0) ↔ ¬ ∃ i, possible l p i ∧ C i := by
  constructor
  · rintro h ⟨i,⟨hi,⟨x,hx⟩⟩,hc⟩
    have hz := (mass_test l C (hp x)).2.mp (h x) i hi hc
    grind
  · intro h x
    apply (mass_test l C (hp x)).2.mpr
    intro i hi hc
    have hn : ¬ 0 < p x i := fun hx => h ⟨i,⟨hi,x,hx⟩,hc⟩
    have := hp x i hi
    grind

theorem family_positive {l : List X} {p : I → X → R}
    (hp : ∀ x i, i ∈ l → 0 ≤ p x i) (C : X → Prop) :
    (∃ x, 0 < mass l (p x) C) ↔ ∃ i, possible l p i ∧ C i := by
  constructor
  · rintro ⟨x,hx⟩
    apply Classical.byContradiction
    intro h
    have hz := (family_zero hp C).mpr h x
    grind
  · intro h
    apply Classical.byContradiction
    intro hx
    apply (family_zero hp C).mp _ h
    intro x
    have hn := (mass_test l C (hp x)).1
    have hz : ¬ 0 < mass l (p x) C := fun ht => hx ⟨x,ht⟩
    grind

/-- Nonvacuous operational implication equals nonempty supported inclusion. -/
theorem characterize {l : List X} {p : I → X → R}
    (hp : ∀ x i, i ∈ l → 0 ≤ p x i) (A B : X → Prop) :
    valid l p A B ↔ onSupport (possible l p) A B := by
  unfold valid onSupport
  rw [family_positive hp, family_zero hp]
  grind

/-- Full implication tables agree exactly when their unions of supports agree. -/
theorem invariant_iff {l m : List X} {p : I → X → R} {q : J → X → R}
    (hp : ∀ x i, i ∈ l → 0 ≤ p x i) (hq : ∀ x i, i ∈ m → 0 ≤ q x i) :
    (∀ A B, valid l p A B ↔ valid m q A B) ↔ possible l p = possible m q := by
  simp only [characterize hp, characterize hq, recover]

/-- The same criterion for records matched by f. This does not require that
the coarse experiment was performed by pooling the fine one. -/
theorem matched_iff {l : List X} {m : List Y} {p : I → X → R} {q : J → Y → R}
    (hp : ∀ x i, i ∈ l → 0 ≤ p x i) (hq : ∀ x i, i ∈ m → 0 ≤ q x i)
    (f : X → Y) :
    (∀ A B, valid l p (A ∘ f) (B ∘ f) ↔ valid m q A B) ↔
    image f (possible l p) = possible m q := by
  simp only [characterize hp, characterize hq, pullback, recover]

/-! ## From binary agreement to support in any partition

The same unnormalized weight w b must be used when testing a proper
block b against its complement and when including it in the partition.
We need the binary comparisons only for blocks of that partition.
The record here is the successful label, with no failure label.
-/

/-- Only the lower half of the strict error bound is needed. Positivity
of w follows, so no separate nonnegativity assumption is necessary. -/
theorem binary_weight_pos {w Z p : R} (hz : 0 < Z)
    (h : -p < w/Z - p) : 0 < w := by
  have hq : 0 < w/Z := by grind
  rw [Field.div_eq_mul_inv, Field.IsOrdered.lt_mul_inv_iff_mul_lt _ _ hz] at hq
  grind

/-- A strict binary error bound below the pooled probability preserves
all nonvacuous implications, even if the partition has a new denominator. -/
theorem binary_error_transfer {l : List X} {proper : X → Prop}
    {w Z p : X → R} {D : R} (hl : ∀ b ∈ l, proper b)
    (hz : ∀ b, proper b → 0 < Z b) (hd : 0 < D)
    (hp : ∀ b, proper b → 0 < p b)
    (he : ∀ b, proper b → -p b < w b / Z b - p b ∧ w b / Z b - p b < p b) :
    ∀ A B, valid l (fun (_ : Unit) b => w b / D) A B ↔
      valid l (fun (_ : Unit) => p) A B := by
  have hq (b : X) (h : b ∈ l) : 0 < w b / D := by
    have hb := hl b h
    have hw := binary_weight_pos (hz b hb) (he b hb).1
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos hw (Field.IsOrdered.inv_pos_iff.mpr hd)
  apply (invariant_iff (p := fun (_ : Unit) b => w b / D)
    (q := fun (_ : Unit) => p) (l := l) (m := l)
    (fun _ b h => Preorder.le_of_lt (hq b h))
    (fun _ b h => Preorder.le_of_lt (hp b (hl b h)))).mpr
  funext b
  apply propext
  exact ⟨fun ⟨h,_⟩ => ⟨h,(),hp b (hl b h)⟩, fun ⟨h,_⟩ => ⟨h,(),hq b h⟩⟩

/-- Exact binary agreement implies the preceding strict bound for
every proper block of positive pooled mass. -/
theorem binary_exact_transfer {l : List X} {proper : X → Prop}
    {w Z p : X → R} {D : R} (hl : ∀ b ∈ l, proper b)
    (hz : ∀ b, proper b → 0 < Z b) (hd : 0 < D)
    (hp : ∀ b, proper b → 0 < p b)
    (he : ∀ b, proper b → w b / Z b = p b) :
    ∀ A B, valid l (fun (_ : Unit) b => w b / D) A B ↔
      valid l (fun (_ : Unit) => p) A B := by
  apply binary_error_transfer hl hz hd hp
  intro b hb
  rw [he b hb]
  have := hp b hb
  grind

/-- With positive pooled mass at each block, positivity of the corresponding
binary probabilities is necessary and sufficient for equal implication tables.
The binary and partition experiments use the same numerator. -/
theorem binary_support_iff {l : List X} {w Z p : X → R} {D : R}
    (hw : ∀ b ∈ l, 0 ≤ w b) (hz : ∀ b ∈ l, 0 < Z b) (hd : 0 < D)
    (hp : ∀ b ∈ l, 0 < p b) :
    (∀ A B, valid l (fun (_ : Unit) b => w b / D) A B ↔
      valid l (fun (_ : Unit) => p) A B) ↔ ∀ b ∈ l, 0 < w b / Z b := by
  have hq (b : X) (hb : b ∈ l) : 0 ≤ w b / D := by
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg (hw b hb)
      (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hd))
  have same (b : X) (hb : b ∈ l) : 0 < w b / D ↔ 0 < w b / Z b := by
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv,
      Field.IsOrdered.lt_mul_inv_iff_mul_lt _ _ hd,
      Field.IsOrdered.lt_mul_inv_iff_mul_lt _ _ (hz b hb)]
    grind
  rw [invariant_iff (p := fun (_ : Unit) b => w b / D)
    (q := fun (_ : Unit) => p) (l := l) (m := l)
    (fun _ b h => hq b h) (fun _ b h => Preorder.le_of_lt (hp b h))]
  constructor
  · intro heq b hb
    have h : possible l (fun (_ : Unit) b => w b / D) b := by
      rw [heq]
      exact ⟨hb,(),hp b hb⟩
    obtain ⟨_,hx⟩ := h.2
    exact (same b hb).mp hx
  · intro h
    funext b
    apply propext
    exact ⟨fun ⟨hb,_⟩ => ⟨hb,(),hp b hb⟩,
      fun ⟨hb,_⟩ => ⟨hb,(),(same b hb).mpr (h b hb)⟩⟩

/-- Nonvacuity alone blocks reflexivity on C, strengthening A to C, and
contraposition of A to B. All three rejected implications satisfy the
inclusion test on S, because their premises have no supported witness. -/
theorem nonvacuity_example :
    let S := fun i : Bool => i = true
    let A := fun _ : Bool => True
    let B := S
    let C := fun i => ¬ S i
    onSupport S A B ∧ (∀ i, C i → A i) ∧
    (¬ ∃ i, S i ∧ C i) ∧
    ¬ onSupport S C C ∧ ¬ onSupport S C B ∧
    ¬ onSupport S (fun i => ¬ B i) (fun i => ¬ A i) := by
  simp [onSupport]

end FamilySupport
