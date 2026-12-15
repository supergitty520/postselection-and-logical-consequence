import Std

open Std Lean.Grind

namespace HiddenModel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-!
## 四路径的三角不等式

逐个隐态重排下标，令 i 为确定的实际路径，j、k、ℓ 分别为它在
A = 12|34、B = 13|24、C = 14|23 中的搭档。
Dj、Dk、Dl 分别表示只问 j、k、ℓ 时的末端成功响应。
共享选择性核使分块 ij、ik、iℓ 的响应在二分与三分中分别复用 A、B、C。
例如对 ij|k|ℓ，三分通道凸等价作用于末端效应，清去分母即为 triA。
仅用响应层假设，不引入额外的符号门、量子态或积分公理。
-/

structure Four (R : Type) [Field R] [LE R] where
  base : R
  A : R
  B : R
  C : R
  Dj : R
  Dk : R
  Dl : R
  triA : 2 * A + base = A + Dk + Dl
  triB : 2 * B + base = B + Dj + Dl
  triC : 2 * C + base = C + Dj + Dk
  half : base ≤ 2 * Dj

/-- 只要 Dj 通道可以写成恒等与非负余项的等权混合，便取得 Four.half。 -/
theorem half_of_mixture (base Dj remainder : R)
    (h : 2 * Dj = base + remainder) (hr : 0 ≤ remainder) :
    base ≤ 2 * Dj := by grind

theorem local_identity (x : Four R) :
    x.B + x.C - x.A = 2 * x.Dj - x.base := by
  have ha := x.triA
  have hb := x.triB
  have hc := x.triC
  grind

def total (rows : List (R × Four R)) (f : Four R → R) : R :=
  (rows.map (fun z => z.1 * f z.2)).sum

/-- 三分等式还精确确定了单点通道中的余量，即 B+C−A。 -/
theorem remainder (x : Four R) : 0 ≤ x.B + x.C - x.A ∧
    2 * x.Dj = x.base + (x.B + x.C - x.A) := by
  have h := local_identity x
  have h' := x.half
  grind

/-- 有限隐态分布下的三角不等式。不要求权重归一，非负便足够。 -/
theorem triangle (rows : List (R × Four R)) (hμ : ∀ z ∈ rows, 0 ≤ z.1) :
    total rows Four.A - total rows Four.B - total rows Four.C ≤ 0 := by
  induction rows with
  | nil => simp [total]; grind
  | cons z zs ih =>
    have ht := ih (fun u hu => hμ u (List.mem_cons_of_mem _ hu))
    have hz := hμ z (by simp)
    have h1 := local_identity z.2
    have h2 := z.2.half
    have h3 : z.2.A ≤ z.2.B + z.2.C := by grind
    have h4 := OrderedRing.mul_le_mul_of_nonneg_left h3 hz
    simp only [total, List.map_cons, List.sum_cons] at ht ⊢
    grind

#print axioms HiddenModel.triangle

/-!
## 任意路径数的子集必要条件

对一条确定路径 i，peers 列出其余路径，K(U) 表示选择性核在该隐态上的
末端成功响应，选择的块是所有路径去掉 U，故 K([]) 即无操作响应。
对不含 i 且不交的 {j}、T，第三块含 i。三分等价中的两侧对该隐态
分别是 2K({j}∪T)+K(∅) 与 K({j}∪T)+K({j})+K(T)。
T 为空时等式自动成立。半恒等只用到 K(∅) ≤ 2K(U)。
-/

noncomputable section
open Classical

variable {I : Type}

def amount (s : List I) (f : I → R) : R := (s.map f).sum

def mag (r : R) : R := if r ≤ 0 then -r else r

theorem mag_nonneg (r : R) : 0 ≤ mag r := by
  unfold mag
  split <;> grind

theorem mag_add (a b : R) : mag (a+b) ≤ mag a + mag b := by
  unfold mag
  split <;> split <;> split <;> grind

structure Row (R I : Type) [Field R] [LE R] (peers : List I) where
  weight : R
  weight_nonneg : 0 ≤ weight
  K : List I → R
  half : ∀ U : List I, U ⊆ peers → U.Nodup → K [] ≤ 2 * K U
  tri : ∀ (j : I) (s : List I), j :: s ⊆ peers → (j :: s).Nodup →
    2 * K (j :: s) + K [] = K (j :: s) + K [j] + K s

variable {peers : List I}

def delta (x : Row R I peers) (j : I) : R := x.K [] - x.K [j]

/-- 三分等价迫使任一被排除的集合所带来的差异逐项相加。 -/
theorem omitted (x : Row R I peers) (s : List I) (hs : s ⊆ peers) (hn : s.Nodup) :
    amount s (delta x) = x.K [] - x.K s := by
  induction s with
  | nil => simp [amount]; grind
  | cons j t ih =>
    have ha := x.tri j t hs hn
    have hb := ih (fun _ h => hs (List.mem_cons_of_mem j h)) (List.nodup_cons.mp hn).2
    simp only [amount, List.map_cons, List.sum_cons, delta] at hb ⊢
    grind

theorem positive_part (s : List I) (d : I → R) :
    amount s (fun j => mag (d j)) + amount s d =
      2 * amount (s.filter fun j => decide (0 < d j)) d := by
  induction s with
  | nil => simp [amount]; grind
  | cons j t ih =>
    by_cases hj : 0 < d j
    · have hj' : ¬ d j ≤ 0 := by grind
      simp only [amount, List.map_cons, List.sum_cons, List.filter_cons,
        hj, decide_true, if_true] at ih ⊢
      rw [show mag (d j) = d j by simp [mag, hj']]
      grind
    · have hj' : d j ≤ 0 := by grind
      simp only [amount, List.map_cons, List.sum_cons, List.filter_cons,
        hj, decide_false, Bool.false_eq_true, if_false] at ih ⊢
      rw [show mag (d j) = -d j by simp [mag, hj']]
      grind

theorem row_budget (x : Row R I peers) (hn : peers.Nodup) :
    amount peers (fun j => mag (delta x j)) ≤ x.K peers := by
  let P := peers.filter fun j => decide (0 < delta x j)
  have sub : P.Sublist peers := List.filter_sublist
  have hp := x.half P sub.subset (sub.nodup hn)
  have he := omitted x P sub.subset (sub.nodup hn)
  have ht := omitted x peers (fun _ h => h) hn
  have hs := positive_part peers (delta x)
  change _ = 2 * amount P (delta x) at hs
  grind

def others (s : List I) (j : I) : List I :=
  s.filter (fun k => decide (k ≠ j))

theorem amount_without (s : List I) (f : I → R) (j : I) (hj : j ∈ s)
    (hn : s.Nodup) : amount s f = f j + amount (others s j) f := by
  induction s with
  | nil => simp at hj
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp hn
    by_cases h : a = j
    · subst a
      have ho : others s j = s := by
        apply List.filter_eq_self.mpr
        intro x hx
        have : x ≠ j := fun e => ha (e ▸ hx)
        simp [this]
      have hcons : others (j :: s) j = s := by simp [others] at ho ⊢; exact ho
      rw [hcons]
      simp [amount]
    · have hh : j ∈ s := (List.mem_cons.mp hj).resolve_left (Ne.symm h)
      have hi := ih hh hs
      have hcons : others (a :: s) j = a :: others s j := by simp [others, h]
      rw [hcons]
      simp only [amount, List.map_cons, List.sum_cons] at hi ⊢
      grind

/-- 从仅排除 j 的二分响应，恢复实际的两路径合并响应与单路径响应之差。 -/
theorem pair_delta (x : Row R I peers) (hn : peers.Nodup) (j : I) (hj : j ∈ peers) :
    x.K (others peers j) - x.K peers = delta x j := by
  have sub : (others peers j).Sublist peers := List.filter_sublist
  have ha := omitted x peers (fun _ h => h) hn
  have hb := omitted x (others peers j) sub.subset (sub.nodup hn)
  have he := amount_without peers (delta x) j hj hn
  grind

theorem amount_add (s : List I) (f g : I → R) :
    amount s (fun i => f i + g i) = amount s f + amount s g := by
  induction s with
  | nil => simp [amount]; grind
  | cons a s ih =>
    simp only [amount, List.map_cons, List.sum_cons] at ih ⊢
    grind

omit [LawfulOrderLT R] in
theorem amount_le (s : List I) (f g : I → R) (h : ∀ i ∈ s, f i ≤ g i) :
    amount s f ≤ amount s g := by
  induction s with
  | nil => simp [amount]
  | cons a s ih =>
    have ht := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    exact OrderedAdd.add_le_add (h a (by simp)) ht

theorem amount_scale (s : List I) (c : R) (f : I → R) :
    amount s (fun i => c * f i) = c * amount s f := by
  induction s with
  | nil => simp [amount]; grind
  | cons a s ih =>
    simp only [amount, List.map_cons, List.sum_cons] at ih ⊢
    grind

theorem amount_zero (s : List I) : amount s (fun _ => (0 : R)) = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [amount, List.map_cons, List.sum_cons] at ih ⊢
    grind

theorem amount_mag_sub {s t : List I} (f : I → R) (h : s.Sublist t) :
    amount s (fun i => mag (f i)) ≤ amount t (fun i => mag (f i)) := by
  induction h with
  | slnil => simp [amount]
  | cons a _ ih =>
    have hz := mag_nonneg (f a)
    simp only [amount, List.map_cons, List.sum_cons] at ih ⊢
    grind
  | cons₂ a _ ih =>
    exact OrderedAdd.add_le_add (Std.le_refl _) ih

theorem amount_flip (s t : List I) (f : I → I → R) :
    amount s (fun i => amount t (f i)) =
    amount t (fun j => amount s (fun i => f i j)) := by
  induction s with
  | nil => exact (amount_zero t).symm
  | cons a s ih =>
    change amount t (f a) + amount s (fun i => amount t (f i)) =
      amount t (fun j => f a j + amount s (fun i => f i j))
    rw [amount_add, ih]


/-- 按预存路径 i 汇总隐态。solo 为该路径单独测得且筛选成功的联合权重；
side j 是合并 {i,j} 后，来自预存 i 那部分的联合权重。 -/
def solo (xs : List (Row R I peers)) : R :=
  amount xs (fun x => x.weight * x.K peers)

def side (xs : List (Row R I peers)) (j : I) : R :=
  amount xs (fun x => x.weight * x.K (others peers j))

theorem mag_scale (a b : R) (ha : 0 ≤ a) : mag (a*b) = a * mag b := by
  by_cases h : b ≤ 0
  · have h1 := OrderedRing.mul_le_mul_of_nonneg_left h ha
    have le : a*b ≤ 0 := by grind
    simp only [mag, h, le, if_true]
    grind
  · have h1 := OrderedRing.mul_nonneg ha (show 0 ≤ b by grind)
    unfold mag
    split <;> grind

theorem combined_budget (xs : List (Row R I peers)) (hn : peers.Nodup) :
    amount peers (fun j => mag (side xs j - solo xs)) ≤ solo xs := by
  induction xs with
  | nil =>
    have he : ∀ j : I, mag (side ([] : List (Row R I peers)) j -
        solo ([] : List (Row R I peers))) = 0 := by
      intro j
      simp only [side, solo, amount, List.map_nil, List.sum_nil]
      unfold mag; split <;> grind
    simp only [he, amount_zero]
    exact Std.le_refl _
  | cons x xs ih =>
    let f := fun j => x.weight * mag (delta x j)
    let g := fun j => mag (side xs j - solo xs)
    have he : ∀ j ∈ peers, mag (side (x::xs) j - solo (x::xs)) ≤ f j + g j := by
      intro j hj
      have hd : side (x::xs) j - solo (x::xs) =
          x.weight * delta x j + (side xs j - solo xs) := by
        rw [← pair_delta x hn j hj]
        simp only [side, solo, amount, List.map_cons, List.sum_cons]
        grind
      rw [hd]
      have hh := mag_add (x.weight * delta x j) (side xs j - solo xs)
      rw [mag_scale _ _ x.weight_nonneg] at hh
      exact hh
    apply Std.le_trans (amount_le peers _ _ he)
    rw [amount_add peers f g]
    have h₁ : amount peers f ≤ x.weight * x.K peers := by
      unfold f
      rw [amount_scale]
      exact OrderedRing.mul_le_mul_of_nonneg_left (row_budget x hn) x.weight_nonneg
    exact OrderedAdd.add_le_add h₁ ih


def arrow (nodes : List I) (rows : ∀ i : I, List (Row R I (others nodes i)))
    (i j : I) : R :=
  if j = i then 0 else side (rows i) j - solo (rows i)

def gap (nodes : List I) (rows : ∀ i : I, List (Row R I (others nodes i)))
    (i j : I) : R := arrow nodes rows i j + arrow nodes rows j i

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- 非对角元即合并两条路径的联合权重减去两项逐条联合权重。 -/
theorem gap_eq (nodes : List I) (rows : ∀ i : I, List (Row R I (others nodes i)))
    (i j : I) (hne : i ≠ j) :
    gap nodes rows i j =
      (side (rows i) j + side (rows j) i) - solo (rows i) - solo (rows j) := by
  simp only [gap, arrow, hne, Ne.symm hne, if_false]
  grind

theorem sum_off_diagonal (s : List I) (i : I) (f : I → R) :
    amount s (fun j => mag (if j = i then 0 else f j)) =
    amount (others s i) (fun j => mag (f j)) := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    by_cases h : j = i
    · subst j
      have hz : mag (0 : R) = 0 := by unfold mag; split <;> grind
      have he : others (i::s) i = others s i := by simp [others]
      rw [he]
      simp only [amount, List.map_cons, List.sum_cons, if_true, hz] at ih ⊢
      grind
    · have he : others (j::s) i = j :: others s i := by simp [others, h]
      rw [he]
      simp only [amount, List.map_cons, List.sum_cons, h, if_false] at ih ⊢
      rw [ih]

/-- 任意子集的必要容量不等式。用 nodes 的子序列表示子集，双重求和使
无向边各出现两次，故右边乘二。零对角项不计。左边是联合权重差的绝对值，
不含后选择归一化。在均匀末态模型中，代入 solo_i=ρ_ii/n、
gap_ij=2 Re(ρ_ij)/n，消去公共因子即可得到文中的图容量必要条件。 -/
theorem graph_budget (nodes : List I) (hn : nodes.Nodup)
    (rows : ∀ i : I, List (Row R I (others nodes i)))
    (s : List I) (hs : s.Sublist nodes) :
    amount s (fun i => amount s (fun j => mag (gap nodes rows i j))) ≤
      2 * amount s (fun i => solo (rows i)) := by
  let f := fun i j => mag (arrow nodes rows i j)
  have hrow : ∀ i ∈ s, amount s (f i) ≤ solo (rows i) := by
    intro i _
    unfold f arrow
    rw [sum_off_diagonal]
    have hn' : (others nodes i).Nodup :=
      List.Sublist.nodup List.filter_sublist hn
    have hsub : (others s i).Sublist (others nodes i) := hs.filter _
    exact Std.le_trans (amount_mag_sub _ hsub) (combined_budget (rows i) hn')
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

#print axioms HiddenModel.graph_budget

/-- 均匀筛选所需的代数换元。scale 为路径数，diag 是对角元，
off 为实部矩阵清掉对角线后的值。此处只假设实系数与联合权重的对应，
并不在本文件内建模复数希尔伯特空间。左边按无向边各计两次。 -/
theorem graph_capacity (nodes : List I) (hn : nodes.Nodup)
    (rows : ∀ i : I, List (Row R I (others nodes i)))
    (s : List I) (hs : s.Sublist nodes) (scale : R) (hscale : 0 < scale)
    (diag : I → R) (off : I → I → R)
    (hd : ∀ i ∈ s, diag i = scale * solo (rows i))
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * off i j = scale * gap nodes rows i j)
    (hz : ∀ i ∈ s, off i i = 0) :
    amount s (fun i => amount s (fun j => mag (off i j))) ≤ amount s diag := by
  have hc := graph_budget nodes hn rows s hs
  have hnn : 0 ≤ scale := by grind
  have hrows : ∀ i ∈ s, 2 * amount s (fun j => mag (off i j)) ≤
      scale * amount s (fun j => mag (gap nodes rows i j)) := by
    intro i hi
    rw [← amount_scale, ← amount_scale]
    apply amount_le
    intro j hj
    have h : 2 * off i j = scale * gap nodes rows i j := by
      by_cases e : i = j
      · subst j
        rw [hz i hi]
        simp only [gap, arrow, if_true]
        grind
      · exact ho i hi j hj e
    have hm := congrArg mag h
    rw [mag_scale _ _ (show (0 : R) ≤ 2 by grind), mag_scale _ _ hnn] at hm
    exact Std.le_of_eq hm
  have hv := amount_le s _ _ hrows
  rw [amount_scale, amount_scale] at hv
  have hdiag : amount s (fun i => scale * solo (rows i)) ≤ amount s diag := by
    apply amount_le
    intro i hi
    exact Std.le_of_eq (hd i hi).symm
  rw [amount_scale] at hdiag
  have hh := OrderedRing.mul_le_mul_of_nonneg_left hc hnn
  grind

#print axioms HiddenModel.graph_capacity

end
end HiddenModel
