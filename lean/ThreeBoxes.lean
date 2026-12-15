import Std
/-!
三盒筛选翻转率。仅依赖 Lean 4 标准库。
以给定联合频率为输入。四个分块允许各自独立的双向翻转，
使用同一组预存质量 x,y,z。全部结论适用于带可判定比较的线性有序域。
本文件不从希尔伯特空间算子推导输入，也不假设实际测量数据。
-/
open Lean.Grind Std
namespace ThreeBoxes
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

/-- a,b,c 为路径先验质量，g 为无中间测量成功率。
    A,Ac 是查 A 组中单点与补集的成功联合质量，B,Bc 同理。 -/
def Legal (a b c g A Ac B Bc : R) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧ 0 ≤ g ∧ g ≤ 1 ∧
  0 ≤ A ∧ A ≤ a ∧ 0 ≤ Ac ∧ Ac ≤ b+c ∧
  0 ≤ B ∧ B ≤ b ∧ 0 ≤ Bc ∧ Bc ≤ a+c

def magnitude (v : R) : R := if v ≤ 0 then -v else v
def larger (x y : R) : R := if x ≤ y then y else x
def smaller (x y : R) : R := if x ≤ y then x else y

/-- 只查某一单点时，式（4）中两个分块的绝对偏差之和。 -/
def cost (g u v x : R) : R :=
  magnitude (u-x) + magnitude (v-(g-x))

def Within (a b c g A Ac B Bc D : R) : Prop :=
  ∃ x y z : R,
    0 ≤ x ∧ x ≤ a ∧ 0 ≤ y ∧ y ≤ b ∧ 0 ≤ z ∧ z ≤ c ∧ x+y+z = g ∧
    cost g A Ac x ≤ D ∧ cost g B Bc y ≤ D

/-- 两个实数的最小封闭区间外的超出量，此处端点为 0 和 c。 -/
def outside (z c : R) : R := larger 0 (larger (-z) (z-c))

def threshold (c g A Ac B Bc : R) : R :=
  let z := ((A+Ac)+(B+Bc))/2 - A - B
  let d := larger (magnitude (A+Ac-g)) (magnitude (B+Bc-g))
  larger d (outside z c)

private theorem larger_le (x y D : R) :
    larger x y ≤ D ↔ x ≤ D ∧ y ≤ D := by
  unfold larger
  split <;> grind

private theorem mag_le (x D : R) :
    magnitude x ≤ D ↔ x ≤ D ∧ -x ≤ D := by
  unfold magnitude
  split <;> grind

private theorem row_iff (g u v x D : R) :
    cost g u v x ≤ D ↔
    u+v-g ≤ D ∧ -(u+v-g) ≤ D ∧
    (g+u-v-D)/2 ≤ x ∧ x ≤ (g+u-v+D)/2 := by
  unfold cost magnitude
  split <;> split <;> grind

private theorem fill (l m u v s t : R)
    (h1 : l ≤ u) (h2 : m ≤ v) (h3 : s ≤ t)
    (h4 : l+m ≤ t) (h5 : s ≤ u+v) :
    ∃ x y, l ≤ x ∧ x ≤ u ∧ m ≤ y ∧ y ≤ v ∧ s ≤ x+y ∧ x+y ≤ t := by
  by_cases h : s ≤ l+m
  · exact ⟨l, m, by grind⟩
  · by_cases k : s-m ≤ u
    · exact ⟨s-m, m, by grind⟩
    · exact ⟨u, s-u, by grind⟩

private theorem expand (c g A Ac B Bc D : R) :
    threshold c g A Ac B Bc ≤ D ↔
    ((A+Ac-g ≤ D ∧ -(A+Ac-g) ≤ D) ∧
     (B+Bc-g ≤ D ∧ -(B+Bc-g) ≤ D)) ∧
    0 ≤ D ∧ -(((A+Ac)+(B+Bc))/2 - A - B) ≤ D ∧
      ((A+Ac)+(B+Bc))/2 - A - B - c ≤ D := by
  unfold threshold outside
  simp only [larger_le, mag_le]

theorem lower_bound {a b c g A Ac B Bc D : R}
    (h : Within a b c g A Ac B Bc D) :
    threshold c g A Ac B Bc ≤ D := by
  obtain ⟨x,y,z,hx,hxa,hy,hyb,hz,hzc,hs,hA,hB⟩ := h
  rw [row_iff] at hA hB
  rw [expand]
  grind

private theorem both_le (a u x : R) :
    x ≤ smaller a u ↔ x ≤ a ∧ x ≤ u := by
  unfold smaller
  split <;> grind

theorem realize {a b c g A Ac B Bc D : R}
    (data : Legal a b c g A Ac B Bc) (hD : threshold c g A Ac B Bc ≤ D) :
    Within a b c g A Ac B Bc D := by
  unfold Legal at data
  rw [expand] at hD
  have hA : larger 0 ((g+A-Ac-D)/2) ≤ smaller a ((g+A-Ac+D)/2) := by
    rw [larger_le, both_le, both_le]
    grind
  have hB : larger 0 ((g+B-Bc-D)/2) ≤ smaller b ((g+B-Bc+D)/2) := by
    rw [larger_le, both_le, both_le]
    grind
  have hl : larger 0 ((g+A-Ac-D)/2) + larger 0 ((g+B-Bc-D)/2) ≤ g := by
    unfold larger
    split <;> split <;> grind
  have hu : g-c ≤ smaller a ((g+A-Ac+D)/2) + smaller b ((g+B-Bc+D)/2) := by
    unfold smaller
    split <;> split <;> grind
  obtain ⟨x,y,hx,hxa,hy,hyb,hz,hg⟩ :=
    fill _ _ _ _ _ _ hA hB (by grind) hl hu
  rw [larger_le] at hx hy
  rw [both_le] at hxa hyb
  refine ⟨x, y, g - (x+y), ?_⟩
  rw [row_iff,row_iff]
  grind

theorem three_box_formula {a b c g A Ac B Bc : R}
    (data : Legal a b c g A Ac B Bc) :
    Within a b c g A Ac B Bc (threshold c g A Ac B Bc) ∧
    ∀ D, Within a b c g A Ac B Bc D → threshold c g A Ac B Bc ≤ D :=
  ⟨realize data (by grind), fun _ h => lower_bound h⟩
#print axioms three_box_formula

/-- 一个块的质量为 a，初始通过 s，最终通过 u。
    up 是失败转通过的质量，down 是通过转失败的质量。 -/
def Shift (a s u up down : R) : Prop :=
  0 ≤ up ∧ up ≤ a-s ∧ 0 ≤ down ∧ down ≤ s ∧ s+up-down = u

/-- 两块测量中，显式给出四个方向的运输质量。 -/
def Moves (a d g u v x D : R) : Prop :=
  ∃ i j k l : R,
    Shift a x u i j ∧ Shift d (g-x) v k l ∧ i+j+k+l ≤ D

def Transport (a b c g A Ac B Bc D : R) : Prop :=
  ∃ x y z : R, 0 ≤ x ∧ x ≤ a ∧ 0 ≤ y ∧ y ≤ b ∧
    0 ≤ z ∧ z ≤ c ∧ x+y+z = g ∧
    Moves a (b+c) g A Ac x D ∧ Moves b (a+c) g B Bc y D

private theorem cheapest (a x u : R)
    (hx : 0 ≤ x) (hxa : x ≤ a) (hu : 0 ≤ u) (hua : u ≤ a) :
    ∃ i j, Shift a x u i j ∧ i+j = magnitude (u-x) := by
  unfold magnitude Shift
  split
  · exact ⟨0, x-u, by grind⟩
  · exact ⟨u-x, 0, by grind⟩

private theorem moves_cost {a d g u v x D : R}
    (h : Moves a d g u v x D) : cost g u v x ≤ D := by
  obtain ⟨i,j,k,l,h1,h2,h3⟩ := h
  unfold Shift at h1 h2
  unfold cost magnitude
  split <;> split <;> grind

private theorem cost_moves {a d g u v x D : R}
    (hx : 0 ≤ x) (hxa : x ≤ a) (hy : 0 ≤ g-x) (hyd : g-x ≤ d)
    (hu : 0 ≤ u) (hua : u ≤ a) (hv : 0 ≤ v) (hvd : v ≤ d)
    (h : cost g u v x ≤ D) : Moves a d g u v x D := by
  obtain ⟨i,j,h1,h2⟩ := cheapest a x u hx hxa hu hua
  obtain ⟨k,l,h3,h4⟩ := cheapest d (g-x) v hy hyd hv hvd
  unfold cost at h
  exact ⟨i,j,k,l,h1,h3,by grind⟩

theorem transport_iff {a b c g A Ac B Bc D : R}
    (data : Legal a b c g A Ac B Bc) :
    Transport a b c g A Ac B Bc D ↔ threshold c g A Ac B Bc ≤ D := by
  constructor
  · rintro ⟨x,y,z,hx,hxa,hy,hyb,hz,hzc,hs,hA,hB⟩
    apply lower_bound (a:=a) (b:=b)
    exact ⟨x,y,z,hx,hxa,hy,hyb,hz,hzc,hs,moves_cost hA,moves_cost hB⟩
  · intro h
    obtain ⟨x,y,z,hx,hxa,hy,hyb,hz,hzc,hs,hA,hB⟩ := realize data h
    unfold Legal at data
    refine ⟨x,y,z,hx,hxa,hy,hyb,hz,hzc,hs,?_,?_⟩
    · apply cost_moves _ _ _ _ _ _ _ _ hA <;> grind
    · apply cost_moves _ _ _ _ _ _ _ _ hB <;> grind

/-- 式（7）的可达性及任意可行运输的下界，不预设存在最小解。 -/
theorem transport_minimum {a b c g A Ac B Bc : R}
    (data : Legal a b c g A Ac B Bc) :
    Transport a b c g A Ac B Bc (threshold c g A Ac B Bc) ∧
    ∀ D, Transport a b c g A Ac B Bc D → threshold c g A Ac B Bc ≤ D :=
  ⟨(transport_iff data).mpr (by grind), fun _ h => (transport_iff data).mp h⟩

/-- 等成功率时，三盒最小预算只剩末行的超界量。
    此处 z = g - A - B。这里不形式化量子投影公式。 -/
theorem equal_rate {a b c g A Ac B Bc D : R}
    (data : Legal a b c g A Ac B Bc)
    (hA : A+Ac = g) (hB : B+Bc = g) :
    Transport a b c g A Ac B Bc D ↔ outside (g-A-B) c ≤ D := by
  rw [transport_iff data, expand]
  unfold outside
  simp only [larger_le]
  grind

/-- 白噪声三盒，把理论联合权重作为输入，对所有 0 ≤ r ≤ 1 证明式（11）的预算判据。 -/
theorem white_noise_iff (r D : R) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Transport (1/3) (1/3) (1/3) ((3-2*r)/9)
      (1/9) ((2-2*r)/9) (1/9) ((2-2*r)/9) D ↔
    larger 0 ((2*r-1)/9) ≤ D := by
  have data : Legal ((1:R)/3) (1/3) (1/3) ((3-2*r)/9)
      (1/9) ((2-2*r)/9) (1/9) ((2-2*r)/9) := by
    unfold Legal
    grind (splits := 18)
  rw [transport_iff data, expand, larger_le]
  grind

/-- 理想三盒：D = 1/9 达到下界，且任何更小预算都不可行。 -/
theorem ideal_iff (D : R) :
    Transport (1/3) (1/3) (1/3) (1/9) (1/9) 0 (1/9) 0 D ↔
    1/9 ≤ D := by
  have data : Legal ((1:R)/3) (1/3) (1/3) (1/9) (1/9) 0 (1/9) 0 := by
    unfold Legal
    grind (splits := 18)
  rw [transport_iff data, expand]
  grind

/-- 文稿中效应算子的 1/8 例。只验证给定数值表的精确最优代价。 -/
theorem one_eighth_iff (D : R) :
    Transport (3/8) (3/8) (1/4) (1/4) (3/16) (1/16) (3/16) (1/16) D ↔
    1/8 ≤ D := by
  have data : Legal ((3:R)/8) (3/8) (1/4) (1/4) (3/16) (1/16) (3/16) (1/16) := by
    unfold Legal
    grind (splits := 18)
  rw [transport_iff data, expand]
  grind

/-- 给定白噪声模型的联合权重，零翻转可行当且仅当 r ≤ 1/2。 -/
theorem zero_flip_iff (r : R) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Transport (1/3) (1/3) (1/3) ((3-2*r)/9)
      (1/9) ((2-2*r)/9) (1/9) ((2-2*r)/9) 0 ↔ r ≤ 1/2 := by
  rw [white_noise_iff r 0 hr hr', larger_le]
  grind

#print axioms transport_iff
#print axioms transport_minimum
#print axioms zero_flip_iff
#print axioms equal_rate
#print axioms white_noise_iff
#print axioms ideal_iff
#print axioms one_eighth_iff

end ThreeBoxes
