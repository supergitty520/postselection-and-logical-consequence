import Std
/-!
有限列表上的质量估计。声明四点结论时保留原表无重复条件，
较一般的 strict_subsum 只需被选子表无重复。
-/
open Lean.Grind Std
namespace ListBudget
variable {V R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

attribute [local instance] Lean.Grind.Semiring.natCast

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sum_constant {l : List V} {f : V → R} {r : R}
    (h : ∀ i ∈ l, f i = r) : (l.map f).sum = (l.length : R) * r := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.length_nil, Semiring.natCast_zero,
               Semiring.zero_mul]
  | cons x xs ih =>
    have ht : ∀ i ∈ xs, f i = r := by
      intro i hi
      exact h i (List.mem_cons_of_mem x hi)
    rw [List.map_cons, List.sum_cons, List.length_cons, Semiring.natCast_succ,
        h x (List.mem_cons_self), ih ht]
    grind

theorem length_gt_two {l : List V} (h : 5 ≤ l.length) :
    (2 : R) < (l.length : R) := by
  have hn : l.length = (l.length-5)+5 := by omega
  have h0 : (0 : R) ≤ ((l.length-5 : Nat) : R) := OrderedRing.natCast_nonneg
  have he : (l.length : R) = ((l.length-5 : Nat) : R)+((5:Nat):R) :=
    (congrArg (fun n : Nat => (n : R)) hn).trans (Semiring.natCast_add _ _)
  have h5 : ((5 : Nat) : R) = 5 := (Semiring.ofNat_eq_natCast 5).symm
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem perm_sum {xs ys : List R} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap x y zs =>
    simp only [List.sum_cons]
    grind
  | trans _ _ i j => exact i.trans j

private theorem positive_sum {p : V → R} (hp : ∀ i, 0 < p i)
    {l : List V} (h : 0 < l.length) : 0 < (l.map p).sum := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    have hx := hp x
    by_cases hxs : 0 < xs.length
    · have ht := ih hxs
      grind
    · have hn : xs = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hn, List.map_nil, List.sum_nil]
      grind

/-- 正权重下，严格较短的无重复子表的总质量小于原表。 -/
theorem strict_subsum {p : V → R} {s l : List V}
    (hp : ∀ i, 0 < p i) (hs : s.Nodup) (hm : ∀ i ∈ s, i ∈ l)
    (hlt : s.length < l.length) : (s.map p).sum < (l.map p).sum := by
  classical
  induction s generalizing l with
  | nil =>
    rw [List.map_nil, List.sum_nil]
    exact positive_sum hp hlt
  | cons x xs ih =>
    have hx := hm x List.mem_cons_self
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp hs
    have hrest : ∀ i ∈ xs, i ∈ l.erase x := by
      intro i hi
      have hne : i ≠ x := by
        intro heq
        exact h1 (heq ▸ hi)
      exact (List.mem_erase_of_ne hne).mpr (hm i (List.mem_cons_of_mem x hi))
    have hlen : xs.length < (l.erase x).length := by
      rw [List.length_erase_of_mem hx]
      rw [List.length_cons] at hlt
      omega
    have hsub := ih h2 hrest hlen
    have hsum := perm_sum ((List.perm_cons_erase hx).map p)
    rw [hsum,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    grind

theorem four_lt_one {l : List V} {p : V → R} {a b c d : V}
    (_hn : l.Nodup) (hp : ∀ i, 0 < p i) (hs : (l.map p).sum = 1)
    (hlen : 5 ≤ l.length) (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hd : d ∈ l) (habcd : [a,b,c,d].Nodup) : p a + p b + p c + p d < 1 := by
  have hm : ∀ i ∈ [a,b,c,d], i ∈ l := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h | h
    · exact h.symm ▸ ha
    · exact h.symm ▸ hb
    · exact h.symm ▸ hc
    · exact h.symm ▸ hd
  have hlt := strict_subsum hp habcd hm hlen
  simp only [List.map_cons, List.map_nil, List.sum_nil, List.sum_cons] at hlt
  grind

#print axioms four_lt_one
#print axioms sum_constant
#print axioms length_gt_two
end ListBudget
