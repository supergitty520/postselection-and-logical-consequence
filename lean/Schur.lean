import Std

/-!
## 四路径制备的经典实现

固定起点 i。每条有向边 (i,j) 有正、负两个隐状态，分别以 1/2、0
的概率通过末端均匀筛选。实 Schur 乘子只需读出 m = Mᵢᵢ，x = Mᵢⱼ。
本文件证明响应层的构造及行公式，不预设无限维量子操作的一般结果。
-/

open Std Lean.Grind

namespace Schur

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

structure Pair (R : Type) where
  plus : R
  minus : R

def Pair.valid (p : Pair R) : Prop := 0 ≤ p.plus ∧ 0 ≤ p.minus
def Pair.mass (p : Pair R) : R := p.plus + p.minus

private theorem pair_eq {β : Type} {p q : Pair β}
    (h₁ : p.plus = q.plus) (h₂ : p.minus = q.minus) : p = q := by
  cases p; cases q; simp_all

def allowed (m x : R) : Prop := -m ≤ x ∧ x ≤ m ∧ m ≤ 1

def act (m x : R) (p : Pair R) : Pair R :=
  ⟨((m+x)*p.plus + (m-x)*p.minus)/2,
   ((m-x)*p.plus + (m+x)*p.minus)/2⟩

def success (p : Pair R) : R := p.plus / 2

theorem nonnegative (m x : R) (p : Pair R) (h : allowed m x) (hp : p.valid) :
    (act m x p).valid := by
  obtain ⟨hl,hr,_⟩ := h
  obtain ⟨h₁,h₂⟩ := hp
  have hx : 0 ≤ m+x := by grind
  have hy : 0 ≤ m-x := by grind
  have a := OrderedRing.mul_nonneg hx h₁
  have b := OrderedRing.mul_nonneg hy h₂
  have c := OrderedRing.mul_nonneg hy h₁
  have d := OrderedRing.mul_nonneg hx h₂
  simp only [Pair.valid, act]
  grind

theorem mass (m x : R) (p : Pair R) :
    (act m x p).mass = m * p.mass := by
  simp only [Pair.mass, act]
  grind

theorem substochastic (m x : R) (p : Pair R) (h : allowed m x) (hp : p.valid) :
    (act m x p).valid ∧ (act m x p).mass ≤ p.mass := by
  refine ⟨nonnegative m x p h hp, ?_⟩
  rw [mass]
  have hm : 0 ≤ p.mass := by
    obtain ⟨ha,hb⟩ := hp
    unfold Pair.mass
    grind
  have hh := OrderedRing.mul_le_mul_of_nonneg_right h.2.2 hm
  grind

theorem identity (p : Pair R) : act 1 1 p = p := by
  apply pair_eq <;> simp only [act] <;> grind

theorem flip (p : Pair R) : act 1 (-1) p = ⟨p.minus,p.plus⟩ := by
  apply pair_eq <;> simp only [act] <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem zero (p : Pair R) : act 0 0 p = ⟨0,0⟩ := by
  apply pair_eq <;> simp only [act] <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem select (p : Pair R) :
    act 1 0 p = ⟨p.mass/2,p.mass/2⟩ := by
  apply pair_eq <;> simp only [act, Pair.mass] <;> grind

theorem compose (m x n y : R) (p : Pair R) :
    act m x (act n y p) = act (m*n) (x*y) p := by
  apply pair_eq <;> simp only [act] <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem linear (a b m x n y : R) (p : Pair R) :
    act (a*m+b*n) (a*x+b*y) p =
      ⟨a*(act m x p).plus+b*(act n y p).plus,
       a*(act m x p).minus+b*(act n y p).minus⟩ := by
  apply pair_eq <;> simp only [act] <;> grind

theorem allowed_compose (m x n y : R) (h : allowed m x) (k : allowed n y) :
    allowed (m*n) (x*y) := by
  obtain ⟨ha,hb,hc⟩ := h
  obtain ⟨hd,he,hf⟩ := k
  have hx : 0 ≤ m+x := by grind
  have hy : 0 ≤ m-x := by grind
  have hu : 0 ≤ n+y := by grind
  have hv : 0 ≤ n-y := by grind
  have a := OrderedRing.mul_nonneg hx hu
  have b := OrderedRing.mul_nonneg hy hv
  have c := OrderedRing.mul_nonneg hy hu
  have d := OrderedRing.mul_nonneg hx hv
  have e := OrderedRing.mul_le_mul_of_nonneg_right hc (show 0 ≤ n by grind)
  unfold allowed
  grind

theorem allowed_mix (a m x n y : R) (ha : 0 ≤ a) (hb : a ≤ 1)
    (h : allowed m x) (k : allowed n y) :
    allowed (a*m+(1-a)*n) (a*x+(1-a)*y) := by
  have hc : 0 ≤ 1-a := by grind
  have u := OrderedRing.mul_le_mul_of_nonneg_left h.1 ha
  have v := OrderedRing.mul_le_mul_of_nonneg_left h.2.1 ha
  have w := OrderedRing.mul_le_mul_of_nonneg_left h.2.2 ha
  have r := OrderedRing.mul_le_mul_of_nonneg_left k.1 hc
  have s := OrderedRing.mul_le_mul_of_nonneg_left k.2.1 hc
  have t := OrderedRing.mul_le_mul_of_nonneg_left k.2.2 hc
  unfold allowed
  grind

/-! 每行一条同组边、两条跨组边，共四行。组内边分配总量 1/8，
正负质量之差为 t/4；跨组边分配总量 1/16，差为 −t/8。
前者的分子为 2 ± 4t，这个因子保证同组实部的系数正确。 -/

def mate (t : R) : Pair R := ⟨(2+4*t)/32, (2-4*t)/32⟩
def cross (t : R) : Pair R := ⟨(1-2*t)/32, (1+2*t)/32⟩

theorem initial (t : R) (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    (mate t).valid ∧ (cross t).valid ∧
    4 * ((mate t).mass + (cross t).mass + (cross t).mass) = 1 := by
  simp only [mate, cross, Pair.valid, Pair.mass]
  grind

theorem valid_iff (t : R) (ht : 0 ≤ t) :
    ((mate t).valid ∧ (cross t).valid) ↔ t ≤ 1/2 := by
  simp only [mate, cross, Pair.valid]
  grind

theorem output_mass (t m x y z : R) :
    (act m x (mate t)).mass + (act m y (cross t)).mass +
      (act m z (cross t)).mass = m/4 := by
  rw [mass, mass, mass]
  simp only [mate, cross, Pair.mass]
  grind

def row (t m x y z : R) : R :=
  success (act m x (mate t)) + success (act m y (cross t)) +
  success (act m z (cross t))

theorem row_formula (t m x y z : R) :
    row t m x y z = (2*m+2*t*x-t*y-t*z)/32 := by
  simp only [row, mate, cross, success, act]
  grind

/-- 均匀筛选对应 F 的所有矩阵元为 1/4。
一行实部依次为 1/4、t/4、−t/8、−t/8。 -/
def quantumRow (t m x y z : R) : R :=
  (m*(1/4) + x*(t/4) + y*(-t/8) + z*(-t/8))/4

theorem row_eq_quantum (t m x y z : R) :
    row t m x y z = quantumRow t m x y z := by
  rw [row_formula]
  unfold quantumRow
  grind

/-- 核非负、总质量收缩、末筛频率及失败频率，均按一个起点求和。 -/
theorem implementation (t m x y z : R) (ht : 0 ≤ t) (hu : t ≤ 1/2)
    (hx : allowed m x) (hy : allowed m y) (hz : allowed m z) :
    (act m x (mate t)).valid ∧ (act m y (cross t)).valid ∧
    (act m z (cross t)).valid ∧ row t m x y z = quantumRow t m x y z ∧
    0 ≤ row t m x y z ∧ 0 ≤ m/4 - row t m x y z ∧ m/4 ≤ 1/4 := by
  obtain ⟨ha,hb,_⟩ := initial t ht hu
  have ax := nonnegative m x _ hx ha
  have ay := nonnegative m y _ hy hb
  have az := nonnegative m z _ hz hb
  refine ⟨ax, ay, az, row_eq_quantum t m x y z, ?_⟩
  have hm := output_mass t m x y z
  have h := hx.2.2
  simp only [Pair.mass, Pair.valid, row, success] at ax ay az hm ⊢
  grind

/-- 每个二分配对均有四行。x、y、z 指向三种搭档，顺次保留其中一条边。 -/
theorem rates (t : R) :
    4 * row t 1 1 0 0 = (1+t)/4 ∧
    4 * row t 1 0 1 0 = (2-t)/8 ∧
    4 * row t 1 0 0 1 = (2-t)/8 := by
  simp only [row_formula]
  grind

theorem witness (t : R) :
    4 * row t 1 1 0 0 - 4 * row t 1 0 1 0 - 4 * row t 1 0 0 1 =
      (2*t-1)/4 := by
  obtain ⟨a,b,c⟩ := rates t
  rw [a,b,c]
  grind

/-- t=0 时所有相位都不可见。可改为每条路径单个隐状态，初始质量 1/4，
核乘子为 m，末筛响应为 1/4；这样也保留限制片段内的统计等价。 -/
theorem diagonal_reduction (m x y z : R) :
    row 0 m x y z = (m*(1/4))*(1/4) := by
  rw [row_formula]
  grind

#print axioms Schur.substochastic
#print axioms Schur.compose
#print axioms Schur.linear
#print axioms Schur.allowed_compose
#print axioms Schur.allowed_mix
#print axioms Schur.initial
#print axioms Schur.valid_iff
#print axioms Schur.implementation
#print axioms Schur.rates
#print axioms Schur.witness

end Schur
