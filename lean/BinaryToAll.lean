import BinaryCore
import Partition

/-! From the agreement of actual two-block partitions to the row constraints.
No complement-sum formula is assumed. -/
open Std Lean.Grind Partition BinaryCore
namespace BinaryToAll
variable {V R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def passes (l : List V) (p : V → R) (c : V → V → R) : Prop :=
  ∀ a b, valid l [a,b] → agrees p c [a,b]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem inter_perm' {l t : List V} (c : V → V → R) (h : l.Perm t) :
    inter c l = inter c t := by
  have he : (fun i => mass (c i) l) = (fun i => mass (c i) t) :=
    funext (fun i => mass_perm (c i) h)
  change mass (fun i => mass (c i) l) l / 2 = mass (fun i => mass (c i) t) t / 2
  rw [he, mass_perm _ h]

private theorem mass_add (a b : V → R) (l : List V) :
    mass (fun i => a i + b i) l = mass a l + mass b l := by
  unfold mass
  induction l with
  | nil => simp; grind
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons]
    grind

private theorem remove_head {c : V → V → R} (sym : ∀ i j, c i j = c j i)
    (diag : ∀ i, c i i = 0) (i : V) (t : List V) :
    inter c t = inter c (i::t) - row (i::t) c i := by
  have he : (fun j => mass (c j) (i::t)) = (fun j => c i j + mass (c j) t) := by
    funext j
    simp only [mass, List.map_cons, List.sum_cons, sym j i]
  change mass (fun j => mass (c j) t) t / 2 =
    mass (fun j => mass (c j) (i::t)) (i::t) / 2 - mass (c i) (i::t)
  rw [he, mass_add (c i) (fun j => mass (c j) t) (i::t)]
  simp only [mass, List.map_cons, List.sum_cons, diag]
  grind

private theorem remove_one {l t : List V} {i : V} {c : V → V → R}
    (sym : ∀ i j, c i j = c j i) (diag : ∀ i, c i i = 0)
    (h : l.Perm (i::t)) : inter c t = halfSum l c - row l c i := by
  have he : halfSum l c = inter c (i::t) := inter_perm' c h
  have hr : row l c i = row (i::t) c i := mass_perm (c i) h
  rw [he,hr,remove_head sym diag]

private theorem remove_two {l t : List V} {i j : V} {c : V → V → R}
    (sym : ∀ i j, c i j = c j i) (diag : ∀ i, c i i = 0)
    (h : l.Perm (i::j::t)) :
    inter c t = halfSum l c - row l c i - row l c j + c i j := by
  have he := remove_one sym diag h
  have hr : row l c j = c i j + row (j::t) c j := by
    change mass (c j) l = c i j + mass (c j) (j::t)
    rw [mass_perm _ h]
    simp only [mass, List.map_cons, List.sum_cons, sym j i]
  rw [remove_head sym diag j t, he,hr]
  grind

omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem block_test {l a b : List V} {p : V → R} {c : V → V → R}
    (hs : (l.map p).sum = 1) (ht : passes l p c) (hv : valid l [a,b]) :
    FourBounds.test (mass p a) (inter c a) (inter c b) := by
  obtain ⟨h₁,h₂⟩ := ht a b hv
  have he := h₂ a (by simp)
  have hz := total_formula l p c hs [a,b] hv
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hz
  have hz' : total p c [a,b] = 1 + inter c a + inter c b := by grind
  rw [hz'] at h₁ he
  exact ⟨h₁,he⟩

theorem derive_checks {l : List V} {p : V → R} {c : V → V → R}
    (hall : ∀ i, i ∈ l) (hlen : 3 ≤ l.length)
    (hs : (l.map p).sum = 1) (sym : ∀ i j, c i j = c j i)
    (diag : ∀ i, c i i = 0) (ht : passes l p c) : checks l p c := by
  classical
  constructor
  · intro i
    have h := List.perm_cons_erase (hall i)
    have hne : l.erase i ≠ [] := by
      intro h0
      have he := h.length_eq
      rw [h0] at he
      simp at he
      omega
    have hv : valid l [[i],l.erase i] := by
      exact ⟨by simpa using h.symm, by simp [hne]⟩
    have he := block_test hs ht hv
    rw [mass_singleton, inter_singleton c diag, remove_one sym diag h] at he
    exact he
  · intro i j hij
    have h := List.perm_cons_erase (hall i)
    have hj : j ∈ l.erase i := by
      have := h.mem_iff.mp (hall j)
      simp only [List.mem_cons] at this
      grind
    have h' := h.trans ((List.perm_cons_erase hj).cons i)
    have hne : (l.erase i).erase j ≠ [] := by
      intro h0
      have he := h'.length_eq
      rw [h0] at he
      simp at he
      omega
    have hv : valid l [[i,j],(l.erase i).erase j] := by
      exact ⟨by simpa using h'.symm, by simp [hne]⟩
    have he := block_test hs ht hv
    rw [mass_pair, inter_pair c sym diag, remove_two sym diag h'] at he
    exact he

theorem binary_iff_all {l : List V} {p : V → R} {c : V → V → R}
    (hn : l.Nodup) (hall : ∀ i, i ∈ l)
    (hlen : 3 ≤ l.length) (hex : l.length ≠ 4)
    (hp : ∀ i, 0 < p i) (hs : (l.map p).sum = 1)
    (sym : ∀ i j, c i j = c j i) (diag : ∀ i, c i i = 0) :
    passes l p c ↔ compatible l p c := by
  constructor
  · intro ht
    have tests := derive_checks hall hlen hs sym diag ht
    have hzero := BinaryCore.rigid hn hall hlen hex hp hs sym diag tests
    exact zero_compatible l p c hs hzero
  · exact fun h a b => h [a,b]

#print axioms derive_checks
#print axioms binary_iff_all
end BinaryToAll
