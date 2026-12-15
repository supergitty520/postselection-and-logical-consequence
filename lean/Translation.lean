import SupportLogic

/-! Converse to support invariance, allowing many-to-one translations and
zero-probability outcomes. Only propositions expressible on the target are compared. -/
open Std Lean.Grind SupportLogic
namespace Translation
variable {X Y R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def supported (l : List X) (p : X → R) (x : X) : Prop := x ∈ l ∧ 0 < p x

def preserves (l : List X) (k : List Y) (p : X → R) (q : Y → R) (f : X → Y) : Prop :=
  ∀ (Γ : List (Y → Prop)) (E : Y → Prop),
    consequence k q Γ E ↔ consequence l p (Γ.map (fun P => P ∘ f)) (E ∘ f)

def matchesSupport (l : List X) (k : List Y) (p : X → R) (q : Y → R) (f : X → Y) : Prop :=
  ∀ y, supported k q y ↔ ∃ x, supported l p x ∧ f x = y

variable {l : List X} {k : List Y} {p : X → R} {q : Y → R} {f : X → Y}

theorem counterexample_criterion (hp : ∀ i ∈ l, 0 ≤ p i)
    (Γ : List (X → Prop)) (E : X → Prop) :
    consequence l p Γ E ↔ ¬ ∃ x, supported l p x ∧ counter Γ E x := by
  unfold consequence
  rw [(mass_test _ _ hp).2]
  unfold supported
  constructor
  · rintro h ⟨x,⟨hx,hpos⟩,hbad⟩
    have := h x hx hbad
    grind
  · intro h x hx bad
    have hn := hp x hx
    have hn' : ¬ 0 < p x := fun h' => h ⟨x,⟨hx,h'⟩,bad⟩
    grind

theorem singleton_probe (hp : ∀ i ∈ l, 0 ≤ p i) (f : X → Y) (y : Y) :
    consequence l p [] (fun x => f x ≠ y) ↔ ¬ ∃ x, supported l p x ∧ f x = y := by
  rw [counterexample_criterion hp]
  simp [counter]

/-- Empty premises and one label exclusion per label suffice to detect every failure. -/
theorem probes_iff (hp : ∀ i ∈ l, 0 ≤ p i) (hq : ∀ j ∈ k, 0 ≤ q j) :
    (∀ y, consequence k q [] (fun j => j ≠ y) ↔
      consequence l p [] (fun i => f i ≠ y)) ↔ matchesSupport l k p q f := by
  have one (y : Y) : consequence k q [] (fun j => j ≠ y) ↔ ¬ supported k q y := by
    simpa using singleton_probe hq id y
  unfold matchesSupport
  simp only [one, singleton_probe hp f]
  constructor <;> intro h y <;> simpa using not_congr (h y)

theorem preserves_iff (hp : ∀ i ∈ l, 0 ≤ p i) (hq : ∀ j ∈ k, 0 ≤ q j) :
    preserves l k p q f ↔ matchesSupport l k p q f := by
  constructor
  · intro h
    apply (probes_iff hp hq).mp
    exact fun y => h [] (fun j => j ≠ y)
  · intro hs Γ E
    have trans (x : X) :
        counter (Γ.map (fun P => P ∘ f)) (E ∘ f) x ↔ counter Γ E (f x) := by
      simp [counter]
    rw [counterexample_criterion hq, counterexample_criterion hp]
    apply not_congr
    constructor
    · rintro ⟨y,hy,hbad⟩
      obtain ⟨x,hx,rfl⟩ := (hs y).mp hy
      exact ⟨x,hx,(trans x).mpr hbad⟩
    · rintro ⟨x,hx,hbad⟩
      exact ⟨f x,(hs (f x)).mpr ⟨x,hx,rfl⟩,(trans x).mp hbad⟩

theorem enough_to_test_singletons (hp : ∀ i ∈ l, 0 ≤ p i) (hq : ∀ j ∈ k, 0 ≤ q j) :
    preserves l k p q f ↔
    ∀ y, consequence k q [] (fun j => j ≠ y) ↔ consequence l p [] (fun i => f i ≠ y) :=
  (preserves_iff hp hq).trans (probes_iff hp hq).symm

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- Successive translations compose as long as the intermediate experiment
and the identification of propositions are the same on both sides. -/
theorem compose {Z : Type} {m : List Z} {r : Z → R} {g : Y → Z}
    (h₁ : preserves l k p q f) (h₂ : preserves k m q r g) :
    preserves l m p r (g ∘ f) := by
  intro Γ E
  have h := (h₂ Γ E).trans (h₁ (Γ.map (fun P => P ∘ g)) (E ∘ g))
  simpa only [List.map_map, Function.comp_def] using h

/-- When all propositions are available and the labels have fixed meanings,
an exact change of the consequence relation is equivalent to the appearance
or disappearance of a possible label. -/
theorem fixed_labels_iff {s : X → R}
    (hp : ∀ i ∈ l, 0 ≤ p i) (hs : ∀ i ∈ l, 0 ≤ s i) :
    preserves l l p s id ↔ ∀ i ∈ l, (0 < s i ↔ 0 < p i) := by
  rw [preserves_iff hp hs]
  unfold matchesSupport supported
  simp only [id_eq, exists_eq_right]
  grind

#print axioms compose
#print axioms fixed_labels_iff
#print axioms counterexample_criterion
#print axioms singleton_probe
#print axioms probes_iff
#print axioms preserves_iff
#print axioms enough_to_test_singletons
end Translation
