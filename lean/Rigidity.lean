import Std
namespace Rigidity
open Std Lean.Grind
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {V : Type v}

private theorem extract [DecidableEq V] (l : List V) (f : V → R) {i : V} (h : i ∈ l) :
    (l.map f).sum = f i + ((l.erase i).map f).sum := by
  induction l with
  | nil => simp at h
  | cons k tail ih =>
    by_cases he : k = i
    · subst k
      simp
    · have hi : i ∈ tail := by grind
      have h' := ih hi
      rw [List.erase_cons_tail (show ¬(k == i) = true by simp [he])]
      simp only [List.map_cons, List.sum_cons]
      grind

private theorem zeros (l : List V) (f : V → R) (h : ∀ k ∈ l, f k = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons k tail ih =>
    have h1 := h k (by simp)
    have h2 := ih (fun i hi => h i (by simp [hi]))
    simp only [List.map_cons, List.sum_cons]
    grind

private theorem add (l : List V) (f g : V → R) :
    (l.map (fun k => f k + g k)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp; grind
  | cons k tail ih =>
    simp only [List.map_cons, List.sum_cons]
    grind

private theorem twoPoint (l : List V) (f : V → R)
    (hn : l.Nodup) {i j : V} (hi : i ∈ l) (hj : j ∈ l) (hne : i ≠ j)
    (hz : ∀ k, i ≠ k → j ≠ k → f k = 0) :
    (l.map f).sum = f i + f j := by
  classical
  have hj' : j ∈ l.erase i := (List.mem_erase_of_ne (Ne.symm hne)).mpr hj
  rw [extract l f hi, extract (l.erase i) f hj']
  have h : (((l.erase i).erase j).map f).sum = 0 := by
    apply zeros
    intro k hk
    have hki : i ≠ k := by
      intro heq
      subst k
      exact hn.not_mem_erase (List.mem_of_mem_erase hk)
    have hkj : j ≠ k := by
      intro heq
      subst k
      exact (hn.erase i).not_mem_erase hk
    exact hz k hki hkj
  grind

/-- Every specified nonzero edge has a disjoint nonzero edge.
If all edges touched i or j, each other row would force c i k + c j k = 0.
Summing the i and j rows would then leave exactly twice c i j. -/
theorem exists_disjoint_edges (l : List V) (c : V → V → R)
    (hn : l.Nodup) (hall : ∀ i, i ∈ l) (sym : ∀ i j, c i j = c j i)
    (diag : ∀ i, c i i = 0) (rows : ∀ i, (l.map (c i)).sum = 0)
    (i j : V) (hij : c i j ≠ 0) :
    ∃ k m : V, i ≠ j ∧ i ≠ k ∧ i ≠ m ∧ j ≠ k ∧ j ≠ m ∧ k ≠ m ∧ c k m ≠ 0 := by
  have hne : i ≠ j := by
    intro heq
    subst j
    exact hij (diag i)
  apply Classical.byContradiction
  intro hno
  have outside (k : V) (hik : i ≠ k) (hjk : j ≠ k) : c i k + c j k = 0 := by
    have hz (m : V) (him : i ≠ m) (hjm : j ≠ m) : c k m = 0 := by
      by_cases hkm : k = m
      · subst m
        exact diag k
      · exact Classical.byContradiction
          (fun bad => hno ⟨k,m,hne,hik,him,hjk,hjm,hkm,bad⟩)
    have eq := twoPoint l (c k) hn (hall i) (hall j) hne hz
    rw [rows k, sym k i, sym k j] at eq
    exact eq.symm
  have eq := twoPoint l (fun k => c i k + c j k) hn (hall i) (hall j) hne outside
  rw [add, rows i, rows j] at eq
  change (0:R) + 0 = (c i i + c j i) + (c i j + c j j) at eq
  rw [diag i, diag j, sym j i] at eq
  grind

/-- If every four distinct vertices have total mass less than one,
the row-sum and edge constraints force all coefficients to vanish. -/
theorem rigid (l : List V) (p : V → R) (c : V → V → R)
    (hn : l.Nodup) (hall : ∀ i, i ∈ l) (sym : ∀ i j, c i j = c j i)
    (diag : ∀ i, c i i = 0) (rows : ∀ i, (l.map (c i)).sum = 0)
    (bal : ∀ i j, c i j ≠ 0 → 2*(p i + p j) = 1)
    (small : ∀ i j k m, i ≠ j → i ≠ k → i ≠ m → j ≠ k → j ≠ m → k ≠ m →
      p i + p j + p k + p m < 1) : ∀ i j, c i j = 0 := by
  intro i j
  apply Classical.byContradiction
  intro hij
  obtain ⟨k,m,h₁,h₂,h₃,h₄,h₅,h₆,hkm⟩ :=
    exists_disjoint_edges l c hn hall sym diag rows i j hij
  have bound := small i j k m h₁ h₂ h₃ h₄ h₅ h₆
  have first := bal i j hij
  have second := bal k m hkm
  grind

#print axioms exists_disjoint_edges
#print axioms rigid
end Rigidity
