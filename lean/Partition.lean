import Std

/-!
# Finite partitions and normalized block weights

All weights below have already been divided by the total fine weight W.
A valid partition flattens to a permutation of the given path list, with no
empty blocks. Symmetry and zero diagonal make the ordered double sum for
interference twice the sum over distinct unordered pairs.
-/

namespace Partition
open Std Lean.Grind
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {V : Type v}

def mass (p : V → R) (B : List V) : R := (B.map p).sum

def inter (c : V → V → R) (B : List V) : R :=
  (B.map (fun i => (B.map (c i)).sum)).sum / 2

def weight (p : V → R) (c : V → V → R) (B : List V) : R :=
  mass p B + inter c B

def total (p : V → R) (c : V → V → R) (π : List (List V)) : R :=
  (π.map (weight p c)).sum

def valid (l : List V) (π : List (List V)) : Prop :=
  π.flatten.Perm l ∧ ∀ B ∈ π, B ≠ []

def agrees (p : V → R) (c : V → V → R) (π : List (List V)) : Prop :=
  0 < total p c π ∧ ∀ B ∈ π, weight p c B / total p c π = mass p B

def compatible (l : List V) (p : V → R) (c : V → V → R) : Prop :=
  ∀ π, valid l π → agrees p c π

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem inter_singleton (c : V → V → R) (diag : ∀ i, c i i = 0) (i : V) :
    inter c [i] = 0 := by
  simp only [inter, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, diag]
  grind

theorem inter_pair (c : V → V → R) (sym : ∀ i j, c i j = c j i)
    (diag : ∀ i, c i i = 0) (i j : V) :
    inter c [i,j] = c i j := by
  simp only [inter, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, diag]
  rw [sym j i]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mass_singleton (p : V → R) (i : V) : mass p [i] = p i := by
  simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mass_pair (p : V → R) (i j : V) : mass p [i,j] = p i + p j := by
  simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mass_perm (p : V → R) {l t : List V} (ht : l.Perm t) :
    mass p l = mass p t := by
  unfold mass
  induction ht with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap => simp only [List.map_cons, List.sum_cons]; grind
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mass_append (p : V → R) (l t : List V) :
    mass p (l ++ t) = mass p l + mass p t := by
  unfold mass
  induction l with
  | nil => simp; grind
  | cons _ _ ih =>
    simp only [List.cons_append, List.map_cons, List.sum_cons]
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem mass_flatten (p : V → R) (π : List (List V)) :
    (π.map (mass p)).sum = mass p π.flatten := by
  induction π with
  | nil => rfl
  | cons B _ ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatten_cons, mass_append]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem total_formula (l : List V) (p : V → R) (c : V → V → R)
    (hnorm : (l.map p).sum = 1) (π : List (List V)) (hπ : valid l π) :
    total p c π = 1 + (π.map (inter c)).sum := by
  have split (q : List (List V)) :
      total p c q = (q.map (mass p)).sum + (q.map (inter c)).sum := by
    unfold total
    induction q with
    | nil => simp; grind
    | cons B _ ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [weight]
      grind
  rw [split, mass_flatten, mass_perm p hπ.1, show mass p l = 1 from hnorm]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem zero_sum {X : Type v} (f : X → R) (h : ∀ x, f x = 0)
    (l : List X) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x _ ih =>
    rw [List.map_cons, List.sum_cons, ih, h]
    grind

theorem zero_compatible (l : List V) (p : V → R) (c : V → V → R)
    (hnorm : (l.map p).sum = 1) (hc : ∀ i j, c i j = 0) :
    compatible l p c := by
  have hblock (B : List V) : inter c B = 0 := by
    unfold inter
    rw [zero_sum _ (fun i => zero_sum (c i) (hc i) B)]
    grind
  intro π hπ
  have ht := total_formula l p c hnorm π hπ
  rw [zero_sum _ hblock] at ht
  unfold agrees
  rw [ht]
  constructor
  · grind
  · intro B _
    rw [weight, hblock]
    grind

/-- The merge of i,j leaves the list t of all other outcomes as singletons. -/
def merge (i j : V) (t : List V) : List (List V) := [i,j] :: t.map (fun x => [x])

def pairTests (l : List V) (p : V → R) (c : V → V → R) : Prop :=
  ∀ (i j : V) (t : List V), i ≠ j → (i :: j :: t).Perm l → agrees p c (merge i j t)

theorem valid_merge {l t : List V} {i j : V} (h : (i :: j :: t).Perm l) :
    valid l (merge i j t) := by
  have flat : (t.map (fun x => [x])).flatten = t := by
    clear h
    induction t with
    | nil => rfl
    | cons x _ ih => simp [ih]
  constructor
  · simpa [merge, flat] using h
  · intro B hB
    rcases List.mem_cons.mp hB with rfl | hb
    · simp
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
      simp

omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem compatible_pairTests (l : List V) (p : V → R) (c : V → V → R)
    (h : compatible l p c) : pairTests l p c :=
  fun i j t _ ht => h (merge i j t) (valid_merge ht)

theorem total_merge (l : List V) (p : V → R) (c : V → V → R)
    (sym : ∀ i j, c i j = c j i) (diag : ∀ i, c i i = 0)
    (hnorm : (l.map p).sum = 1) {i j : V} {t : List V} (h : (i :: j :: t).Perm l) :
    total p c (merge i j t) = 1 + c i j := by
  rw [total_formula l p c hnorm _ (valid_merge h), merge, List.map_cons,
    List.sum_cons, inter_pair c sym diag, List.map_map]
  have hz : ∀ k : V, ((inter c) ∘ (fun x => [x])) k = 0 := inter_singleton c diag
  rw [zero_sum _ hz]
  grind

/-- Equation (3): a retained singleton gives an exact inverse formula.
It is the value of the normalized observed probability which appears in
the denominator on the right. -/
theorem recover (l : List V) (p : V → R) (c : V → V → R)
    (sym : ∀ i j, c i j = c j i) (diag : ∀ i, c i i = 0)
    (hnorm : (l.map p).sum = 1) {i j : V} {t : List V} (h : (i :: j :: t).Perm l)
    (k : V) (hk : k ∈ t) (hpk : 0 < p k)
    (hz : 0 < total p c (merge i j t)) :
    [k] ∈ merge i j t ∧ 0 < weight p c [k] / total p c (merge i j t) ∧
    c i j = p k / (weight p c [k] / total p c (merge i j t)) - 1 := by
  refine ⟨List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,hk,rfl⟩), ?_, ?_⟩
  · rw [weight, inter_singleton c diag, mass_singleton, Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos (by grind) (Field.IsOrdered.inv_pos_iff.mpr hz)
  have htot := total_merge l p c sym diag hnorm h
  rw [htot] at hz
  rw [weight, inter_singleton c diag, mass_singleton, htot]
  grind

theorem pairTests_zero (l : List V) (p : V → R) (c : V → V → R)
    (hall : ∀ i, i ∈ l) (hsize : 3 ≤ l.length)
    (hp : ∀ i, 0 < p i) (hnorm : (l.map p).sum = 1)
    (sym : ∀ i j, c i j = c j i) (diag : ∀ i, c i i = 0)
    (h : pairTests l p c) : ∀ i j, c i j = 0 := by
  classical
  intro i j
  by_cases hij : i = j
  · subst j
    exact diag i
  have hj := (List.mem_erase_of_ne (Ne.symm hij) (l:=l)).mpr (hall j)
  let t := (l.erase i).erase j
  have hperm : (i :: j :: t).Perm l :=
    ((List.perm_cons_erase (hall i)).trans
      (List.Perm.cons i (List.perm_cons_erase hj))).symm
  have hlen := hperm.length_eq
  simp only [List.length_cons] at hlen
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil t (List.ne_nil_of_length_pos (by omega))
  obtain ⟨hz, htest⟩ := h i j t hij hperm
  obtain ⟨hmem,_,eq⟩ := recover l p c sym diag hnorm hperm k hk (hp k) hz
  rw [htest [k] hmem, mass_singleton] at eq
  have hpos := hp k
  grind

theorem compatible_iff_zero (l : List V) (p : V → R) (c : V → V → R)
    (hall : ∀ i, i ∈ l) (hsize : 3 ≤ l.length)
    (hp : ∀ i, 0 < p i) (hnorm : (l.map p).sum = 1)
    (sym : ∀ i j, c i j = c j i) (diag : ∀ i, c i i = 0) :
    compatible l p c ↔ ∀ i j, c i j = 0 :=
  ⟨fun h => pairTests_zero l p c hall hsize hp hnorm sym diag
    (compatible_pairTests l p c h), zero_compatible l p c hnorm⟩

theorem compatible_iff_pairTests (l : List V) (p : V → R) (c : V → V → R)
    (hall : ∀ i, i ∈ l) (hsize : 3 ≤ l.length)
    (hp : ∀ i, 0 < p i) (hnorm : (l.map p).sum = 1)
    (sym : ∀ i j, c i j = c j i) (diag : ∀ i, c i i = 0) :
    compatible l p c ↔ pairTests l p c :=
  ⟨compatible_pairTests l p c,
    fun h => zero_compatible l p c hnorm
      (pairTests_zero l p c hall hsize hp hnorm sym diag h)⟩


/-- Twice the Gram inner product between the vector of the given subblock B
and that of the complete list l, expanded in diagonal and off-diagonal terms.
The factor two avoids any division in the additivity argument. -/
def twiceCross (l : List V) (p : V → R) (c : V → V → R) (B : List V) : R :=
  2 * mass p B + (B.map (fun i => (l.map (c i)).sum)).sum

theorem cross_sum (l : List V) (p : V → R) (c : V → V → R)
    (π : List (List V)) (hπ : valid l π) :
    (π.map (twiceCross l p c)).sum = 2 * weight p c l := by
  let z := fun i => (l.map (c i)).sum
  have split (t : List (List V)) :
      (t.map (twiceCross l p c)).sum =
      2 * (t.map (mass p)).sum + (t.map (mass z)).sum := by
    induction t with
    | nil => simp; grind
    | cons B _ ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have h : twiceCross l p c B = 2 * mass p B + mass z B := rfl
      rw [h]
      grind
  rw [split, mass_flatten, mass_flatten, mass_perm p hπ.1, mass_perm z hπ.1]
  change 2 * mass p l + mass z l = 2 * (mass p l + mass z l / 2)
  grind

private theorem sumPos {X : Type v} (f g : X → R) (t : List X)
    (hn : ∀ x ∈ t, 0 ≤ f x) (hz : ∀ x ∈ t, f x = 0 → g x = 0) :
    0 ≤ (t.map f).sum ∧ ((t.map f).sum = 0 → (t.map g).sum = 0) := by
  induction t with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ha, hb⟩ := ih (fun y hy => hn y (by simp [hy]))
      (fun y hy => hz y (by simp [hy]))
    have h := hn x (by simp)
    have h' := hz x (by simp)
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    grind

private theorem cancelR {t a b : R} (ht : 0 < t) (h : a*t ≤ b*t) : a ≤ b := by
  have := OrderedRing.mul_le_mul_of_nonneg_right h
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr ht))
  simpa [Semiring.mul_assoc, Field.mul_inv_cancel (Preorder.ne_of_gt ht),
    Semiring.mul_one] using this

/-- A sufficient condition for the denominator to be positive even before
compatibility has been tested. The sole Gram inequality needed is
4 w(B) w(Ω) ≥ (2 ⟨v_B,v_Ω⟩)^2 for the blocks in the chosen partition.
No normalized probability identities are assumed here. -/
theorem total_pos_of_Cauchy (l : List V) (p : V → R) (c : V → V → R)
    (π : List (List V)) (hπ : valid l π)
    (hw : 0 < weight p c l)
    (cs : ∀ B ∈ π, (twiceCross l p c B)^2 ≤ 4 * weight p c B * weight p c l) :
    0 < total p c π := by
  have hn (B : List V) (hb : B ∈ π) : 0 ≤ weight p c B := by
    have h := cs B hb
    have sq := OrderedRing.sq_nonneg (a := twiceCross l p c B)
    apply cancelR hw
    grind
  have hz (B : List V) (hb : B ∈ π) (he : weight p c B = 0) :
      twiceCross l p c B = 0 := by
    have h := cs B hb
    have sq := OrderedRing.sq_nonneg (a := twiceCross l p c B)
    have h0 : (twiceCross l p c B)^2 = 0 := by rw [he] at h; grind
    grind
  obtain ⟨ha,hb⟩ := sumPos (weight p c) (twiceCross l p c) π hn hz
  rw [cross_sum l p c π hπ] at hb
  unfold total
  grind

/-- Positive semidefiniteness on each two-vector span, written as a
polynomial in independent coefficients, suffices for the Cauchy bound. -/
theorem total_pos_of_span (l : List V) (p : V → R) (c : V → V → R)
    (π : List (List V)) (hπ : valid l π)
    (hw : 0 < weight p c l)
    (gram : ∀ B ∈ π, ∀ a b : R,
      0 ≤ weight p c B * a^2 + twiceCross l p c B * a*b + weight p c l * b^2) :
    0 < total p c π := by
  apply total_pos_of_Cauchy l p c π hπ hw
  intro B hb
  have h := gram B hb (2 * weight p c l) (-(twiceCross l p c B))
  have hid : weight p c B * (2 * weight p c l)^2 +
      twiceCross l p c B * (2 * weight p c l) * (-(twiceCross l p c B)) +
      weight p c l * (-(twiceCross l p c B))^2 =
      4 * weight p c B * weight p c l * weight p c l -
      (twiceCross l p c B)^2 * weight p c l := by grind
  rw [hid] at h
  apply cancelR hw
  grind

#print axioms total_pos_of_span

#print axioms total_pos_of_Cauchy
#print axioms total_formula
#print axioms total_merge
#print axioms recover
#print axioms compatible_iff_zero
#print axioms compatible_iff_pairTests
end Partition

