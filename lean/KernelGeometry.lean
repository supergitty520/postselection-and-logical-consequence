import Std

/-!
# Vanishing trace and incidence of complex subspaces

Coordinates are pairs over an ordered field, with explicitly defined
complex arithmetic. Index lists enumerate rows, columns and coordinates.
With X and Y supplied, we work directly with ρ = XX* and E = Y*Y.
Existence of such factors for positive operators and the identification
of the range of X with the support of ρ are used on paper.
-/

namespace KernelGeometry
open Std Lean.Grind
variable {R : Type} [Field R]
variable {A B C D : Type}

abbrev Coord (R : Type) := R × R
abbrev Mat (A B : Type) (R : Type) := A → B → Coord R

def z : Coord R := (0,0)
def plus (a b : Coord R) : Coord R := (a.1+b.1,a.2+b.2)
def times (a b : Coord R) : Coord R :=
  (a.1*b.1-a.2*b.2, a.1*b.2+a.2*b.1)
def bar (a : Coord R) : Coord R := (a.1,-a.2)
def adj (x : Mat A B R) : Mat B A R := fun i j => bar (x j i)
def sigma (xs : List A) (f : A → Coord R) : Coord R :=
  xs.foldr (fun i a => plus (f i) a) z
def mm (xs : List B) (x : Mat A B R) (y : Mat B C R) : Mat A C R :=
  fun i j => sigma xs (fun k => times (x i k) (y k j))
def tr (xs : List A) (x : Mat A A R) : Coord R :=
  sigma xs (fun i => x i i)

private theorem times_z (a : Coord R) : times a z = z := by
  simp only [times, z, Prod.mk.injEq]; grind

private theorem z_times (a : Coord R) : times z a = z := by
  simp only [times, z, Prod.mk.injEq]; grind

private theorem times_plus (a b c : Coord R) :
    times a (plus b c) = plus (times a b) (times a c) := by
  simp only [times, plus, Prod.mk.injEq]; grind

private theorem times_comm (a b : Coord R) : times a b = times b a := by
  simp only [times, Prod.mk.injEq]; grind

private theorem times_assoc (a b c : Coord R) :
    times (times a b) c = times a (times b c) := by
  simp only [times, Prod.mk.injEq]; grind

private theorem plus_swap (a b c d : Coord R) :
    plus (plus a b) (plus c d) = plus (plus a c) (plus b d) := by
  simp only [plus, Prod.mk.injEq]; grind

private theorem bar_times (a b : Coord R) :
    bar (times a b) = times (bar b) (bar a) := by
  simp only [times, bar, Prod.mk.injEq]; grind

private theorem bar_plus (a b : Coord R) :
    bar (plus a b) = plus (bar a) (bar b) := by
  simp only [plus, bar, Prod.mk.injEq]; grind

private theorem sum_cons (i : A) (xs : List A) (f : A → Coord R) :
    sigma (i::xs) f = plus (f i) (sigma xs f) := rfl

private theorem sum_zero (xs : List A) (f : A → Coord R)
    (h : ∀ i ∈ xs, f i = z) : sigma xs f = z := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [sum_cons, h a List.mem_cons_self, ih (fun i hi => h i (List.mem_cons_of_mem a hi))]
    simp only [z, plus, Prod.mk.injEq]; grind

private theorem sum_plus (xs : List A) (f g : A → Coord R) :
    sigma xs (fun i => plus (f i) (g i)) = plus (sigma xs f) (sigma xs g) := by
  induction xs with
  | nil => simp only [sigma, List.foldr_nil, z, plus, Prod.mk.injEq]; grind
  | cons a xs ih => rw [sum_cons, ih, sum_cons, sum_cons, plus_swap]

private theorem sum_swap (xs : List A) (ys : List B) (f : A → B → Coord R) :
    sigma xs (fun i => sigma ys (f i)) =
    sigma ys (fun j => sigma xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (sum_zero ys (fun _ => z) (fun _ _ => rfl)).symm
  | cons a xs ih =>
    simp only [sum_cons, ih, sum_plus]

private theorem times_sum (xs : List A) (a : Coord R) (f : A → Coord R) :
    times a (sigma xs f) = sigma xs (fun i => times a (f i)) := by
  induction xs with
  | nil => exact times_z a
  | cons i xs ih => rw [sum_cons, times_plus, ih, sum_cons]

private theorem sum_times (xs : List A) (a : Coord R) (f : A → Coord R) :
    times (sigma xs f) a = sigma xs (fun i => times (f i) a) := by
  rw [times_comm, times_sum]
  simp only [times_comm a]

private theorem bar_sum (xs : List A) (f : A → Coord R) :
    bar (sigma xs f) = sigma xs (fun i => bar (f i)) := by
  induction xs with
  | nil => simp only [sigma, List.foldr_nil, bar, z, Prod.mk.injEq]; grind
  | cons i xs ih => rw [sum_cons, bar_plus, ih, sum_cons]

private theorem assoc (bs : List B) (cs : List C)
    (x : Mat A B R) (y : Mat B C R) (v : Mat C D R) :
    mm cs (mm bs x y) v = mm bs x (mm cs y v) := by
  funext i j
  simp only [mm, sum_times, times_sum, times_assoc]
  exact sum_swap cs bs (fun k m => times (x i m) (times (y m k) (v k j)))

private theorem adj_product (bs : List B) (x : Mat A B R) (y : Mat B C R) :
    adj (mm bs x y) = mm bs (adj y) (adj x) := by
  funext i j
  simp only [mm, adj, bar_sum, bar_times]

private theorem tr_rotate (as_ : List A) (bs : List B)
    (x : Mat A B R) (y : Mat B A R) :
    tr as_ (mm bs x y) = tr bs (mm as_ y x) := by
  simp only [tr, mm]
  rw [sum_swap as_ bs (fun i j => times (x i j) (y j i))]
  simp only [times_comm (x _ _)]

/-- Tr(XX* E) = Tr(X* E X). -/
theorem compress (is : List A) (js : List B) (x : Mat A B R) (e : Mat A A R) :
    tr is (mm is (mm js x (adj x)) e) = tr js (mm is (adj x) (mm is e x)) := by
  rw [assoc, tr_rotate, assoc]

/-- Complex trace identity prior to separating the real part. -/
theorem trace_gram (is : List A) (js : List B) (ks : List C)
    (x : Mat A B R) (y : Mat C A R) :
    tr is (mm is (mm js x (adj x)) (mm ks (adj y) y)) =
    tr js (mm ks (adj (mm is y x)) (mm is y x)) := by
  rw [compress, adj_product, assoc is ks, assoc ks is]

def normSq (a : Coord R) : R := a.1^2 + a.2^2

private theorem norm_id (a : Coord R) :
    times (bar a) a = (normSq a,0) := by
  simp only [normSq,times,bar,Prod.mk.injEq]; grind

private theorem sum_real (xs : List A) (f : A → R) :
    sigma xs (fun i => (f i, (0:R))) = ((xs.map f).sum, 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sum_cons, ih, List.map_cons, List.sum_cons]
    simp only [plus, Prod.mk.injEq]; grind

/-- The trace is real and equals the squared Frobenius norm of YX. -/
theorem trace_squares (is : List A) (js : List B) (ks : List C)
    (x : Mat A B R) (y : Mat C A R) :
    tr is (mm is (mm js x (adj x)) (mm ks (adj y) y)) =
    ((js.map (fun j => (ks.map fun k => normSq (mm is y x k j)).sum)).sum,0) := by
  rw [trace_gram]
  change sigma js (fun j => sigma ks (fun k =>
    times (bar (mm is y x k j)) (mm is y x k j))) = _
  simp only [norm_id, sum_real]

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem nonneg_sum (xs : List A) (f : A → R)
    (h : ∀ i, 0 ≤ f i) :
    0 ≤ (xs.map f).sum ∧ ((xs.map f).sum = 0 ↔ ∀ i ∈ xs, f i = 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.forall_mem_cons]
    have := h x
    grind

private theorem sq_zero (a : R) (ha : a^2 = 0) : a = 0 := by
  have hp := OrderedRing.sq_nonneg (a:=a)
  apply Classical.byContradiction
  intro h
  have h' : 0 < a ∨ 0 < -a := by grind
  cases h' with
  | inl H => have := OrderedRing.mul_pos H H; grind
  | inr H => have := OrderedRing.mul_pos H H; grind

private theorem norm_test (a : Coord R) :
    0 ≤ normSq a ∧ (normSq a = 0 ↔ a = z) := by
  have := OrderedRing.sq_nonneg (a:=a.1)
  have := OrderedRing.sq_nonneg (a:=a.2)
  unfold normSq
  refine ⟨by grind, ?_⟩
  constructor
  · intro h
    exact Prod.ext (sq_zero a.1 (by grind)) (sq_zero a.2 (by grind))
  · rintro rfl
    simp only [z]; grind

/-- Zero trace holds precisely when Y annihilates every listed column of X. -/
theorem trace_zero_product (is : List A) (js : List B) (ks : List C)
    (x : Mat A B R) (y : Mat C A R) :
    tr is (mm is (mm js x (adj x)) (mm ks (adj y) y)) = z ↔
    ∀ j ∈ js, ∀ k ∈ ks, mm is y x k j = z := by
  have hk (j : B) := nonneg_sum ks (fun k => normSq (mm is y x k j))
    (fun k => (norm_test _).1)
  have hj := nonneg_sum js (fun j => (ks.map fun k => normSq (mm is y x k j)).sum)
    (fun j => (hk j).1)
  rw [trace_squares]
  simp only [z, Prod.mk.injEq, and_true, hj.2, (hk _).2, (norm_test _).2]

/-- The equivalent column test for E itself, E = Y*Y. -/
theorem trace_zero_columns (is : List A) (js : List B) (ks : List C)
    (x : Mat A B R) (y : Mat C A R) :
    tr is (mm is (mm js x (adj x)) (mm ks (adj y) y)) = z ↔
    ∀ j ∈ js, ∀ i ∈ is, mm is (mm ks (adj y) y) x i j = z := by
  constructor
  · intro h j hj i _
    have hp := (trace_zero_product is js ks x y).mp h j hj
    rw [assoc ks is]
    exact sum_zero ks _ (fun k hk => by rw [hp k hk, times_z])
  · intro h
    rw [compress]
    refine sum_zero js _ ?_
    intro j hj
    exact sum_zero is _ (fun i hi => by rw [h j hj i hi, times_z])

/-- All finite linear combinations of listed columns, allowing repeats. -/
def inSpan (js : List B) (x : Mat A B R) (v : A → Coord R) : Prop :=
  ∃ terms : List (B × Coord R), (∀ t ∈ terms, t.1 ∈ js) ∧
    ∀ i, v i = sigma terms (fun t => times (x i t.1) t.2)

def applyMat (is : List A) (e : Mat A A R) (v : A → Coord R) (i : A) : Coord R :=
  sigma is (fun h => times (e i h) (v h))

/-- On a coordinate enumeration, zero trace iff the whole column
span of X is in the kernel of E. -/
theorem trace_zero_span (is : List A) (js : List B) (ks : List C)
    (x : Mat A B R) (y : Mat C A R) :
    tr is (mm is (mm js x (adj x)) (mm ks (adj y) y)) = z ↔
    ∀ v, inSpan js x v → ∀ i ∈ is, applyMat is (mm ks (adj y) y) v i = z := by
  rw [trace_zero_columns]
  generalize mm ks (adj y) y = e
  constructor
  · rintro h v ⟨terms,ht,hv⟩ i hi
    simp only [applyMat, hv, times_sum, ← times_assoc]
    rw [sum_swap is terms (fun k t => times (times (e i k) (x k t.1)) t.2)]
    refine sum_zero terms _ ?_
    intro t hmem
    rw [← sum_times]
    change times (mm is e x i t.1) t.2 = z
    rw [h t.1 (ht t hmem) i hi, z_times]
  · intro h j hj i hi
    apply h (fun k => x k j) _ i hi
    refine ⟨[(j,(1,0))], ?_, ?_⟩
    · simp [hj]
    · intro k
      simp only [sigma,List.foldr_cons,List.foldr_nil,times,plus,z]
      apply Prod.ext <;> simp only <;> grind

/-- Each coordinate index appears exactly once. -/
def IsBasisList (xs : List A) : Prop := xs.Nodup ∧ ∀ i, i ∈ xs

variable {is : List A} {js : List B} {ks : List C} {T : Type}

/-- Certificates on the row, column and factor indices identify the
listed product with the test over all columns and all output rows. -/
theorem trace_zero_all_columns (hi : IsBasisList is) (hj : IsBasisList js)
    (hk : IsBasisList ks) (x : Mat A B R) (y : Mat C A R) :
    tr is (mm is (mm js x (adj x)) (mm ks (adj y) y)) = z ↔
    (∀ j k, mm is y x k j = z) ∧
    (∀ j i, mm is (mm ks (adj y) y) x i j = z) := by
  constructor
  · intro h
    exact ⟨fun j k => (trace_zero_product is js ks x y).mp h j (hj.2 j) k (hk.2 k),
           fun j i => (trace_zero_columns is js ks x y).mp h j (hj.2 j) i (hi.2 i)⟩
  · intro h
    apply (trace_zero_columns is js ks x y).mpr
    exact fun j _ i _ => h.2 j i

/-- Removing the row restriction in the kernel test for a single span. -/
theorem trace_zero_span_all (hi : IsBasisList is) (js : List B) (ks : List C)
    (x : Mat A B R) (y : Mat C A R) :
    tr is (mm is (mm js x (adj x)) (mm ks (adj y) y)) = z ↔
    ∀ v, inSpan js x v → ∀ i, applyMat is (mm ks (adj y) y) v i = z := by
  rw [trace_zero_span]
  exact ⟨fun h v hv i => h v hv i (hi.2 i), fun h v hv i _ => h v hv i⟩

/-- Finite linear combinations of columns of any preparations. The
preparation index type need not be finite, nor even nonempty. -/
def inJointSpan (x : T → Mat A B R) (v : A → Coord R) : Prop :=
  ∃ terms : List ((T × B) × Coord R),
    ∀ i, v i = sigma terms (fun t => times (x t.1.1 i t.1.2) t.2)

/-- A fixed event has zero trace against every preparation exactly when
its matrix annihilates their joint column span on all coordinates. -/
theorem trace_zero_joint (hi : IsBasisList is) (hj : IsBasisList js)
    (hk : IsBasisList ks) (x : T → Mat A B R) (y : Mat C A R) :
    (∀ t, tr is (mm is (mm js (x t) (adj (x t))) (mm ks (adj y) y)) = z) ↔
    ∀ v, inJointSpan x v → ∀ i, applyMat is (mm ks (adj y) y) v i = z := by
  constructor
  · rintro h v ⟨terms,hv⟩ i
    have hc (t : T) := ((trace_zero_all_columns hi hj hk (x t) y).mp (h t)).2
    generalize mm ks (adj y) y = e at hc ⊢
    simp only [applyMat, hv, times_sum, ← times_assoc]
    rw [sum_swap is terms (fun k t =>
      times (times (e i k) (x t.1.1 k t.1.2)) t.2)]
    refine sum_zero terms _ ?_
    intro t _
    rw [← sum_times]
    change times (mm is e (x t.1.1) i t.1.2) t.2 = z
    rw [hc t.1.1 t.1.2 i, z_times]
  · intro h t
    apply (trace_zero_columns is js ks (x t) y).mpr
    intro j _ i _
    apply h (fun k => x t k j) _ i
    refine ⟨[((t,j),(1,0))], ?_⟩
    intro k
    simp only [sigma,List.foldr_cons,List.foldr_nil,times,plus,z]
    apply Prod.ext <;> simp only <;> grind

end KernelGeometry
