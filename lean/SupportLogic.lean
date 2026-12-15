import Std
/-!
后选择事件的支撑与后承。对应前稿（16）、第二轮稿（10）、（12）。
输入是结果的有限列表及理论概率。证明只比较通过分组映射可共同表述的命题。
不从量子仪器推出概率，也不假定推理规则在物理上变化。
-/
open Lean.Grind Std
namespace SupportLogic

variable {X Y R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- 事件质量。公式在归一化前后都能使用，零质量判据不需要除法。 -/
noncomputable def mass (l : List X) (p : X → R) (C : X → Prop) : R := by
  classical
  exact (l.map (fun x => if C x then p x else 0)).sum

/-- 任意非负权重下，事件为零质量当且仅当其每个成员的权重均为零。 -/
theorem mass_test {p : X → R} (l : List X) (C : X → Prop)
    (hp : ∀ i ∈ l, 0 ≤ p i) :
    0 ≤ mass l p C ∧ (mass l p C = 0 ↔ ∀ i ∈ l, C i → p i = 0) := by
  classical
  induction l with
  | nil => simp [mass]
  | cons x l ih =>
    have hx : 0 ≤ p x := hp x List.mem_cons_self
    have ht : ∀ i ∈ l, 0 ≤ p i := fun i hi => hp i (List.mem_cons_of_mem x hi)
    obtain ⟨hn,hz⟩ := ih ht
    have hw : mass (x :: l) p C = (if C x then p x else 0) + mass l p C := by
      simp only [mass, List.map_cons, List.sum_cons]
    rw [hw,List.forall_mem_cons]
    split <;> grind

theorem full_support {l : List X} {p : X → R} (hp : ∀ i ∈ l, 0 < p i)
    (C : X → Prop) :
    mass l p C = 0 ↔ ∀ i ∈ l, ¬ C i := by
  have hn : ∀ i ∈ l, 0 ≤ p i := by
    intro i hi
    have := hp i hi
    grind
  rw [(mass_test l C hn).2]
  grind

/-- 允许非满支撑。只要支撑一致，每个反例谓词的零质量判定就一致。 -/
theorem support_invariance {l : List X} {p q : X → R}
    (hp : ∀ i ∈ l, 0 ≤ p i) (hq : ∀ i ∈ l, 0 ≤ q i)
    (same : ∀ i ∈ l, p i = 0 ↔ q i = 0) (C : X → Prop) :
    mass l p C = 0 ↔ mass l q C = 0 := by
  rw [(mass_test l C hp).2, (mass_test l C hq).2]
  grind

/-- Γ 全真且结论 E 为假的反例。空前提无额外限制。 -/
def counter (Γ : List (X → Prop)) (E : X → Prop) (x : X) : Prop :=
  (∀ P ∈ Γ, P x) ∧ ¬ E x

def consequence (l : List X) (p : X → R) (Γ : List (X → Prop)) (E : X → Prop) : Prop :=
  mass l p (counter Γ E) = 0

/-- 分组函数 f 把逐条记录映到测量的结果标签，要求在两个给定列表间满射。 -/
def Groups (l : List X) (k : List Y) (f : X → Y) : Prop :=
  (∀ x ∈ l, f x ∈ k) ∧ (∀ y ∈ k, ∃ x ∈ l, f x = y)

theorem regrouping {l : List X} {k : List Y} {f : X → Y} {p : X → R} {q : Y → R}
    (hp : ∀ i ∈ l, 0 < p i) (hq : ∀ j ∈ k, 0 < q j)
    (hf : Groups l k f) (Γ : List (Y → Prop)) (E : Y → Prop) :
    consequence k q Γ E ↔
      consequence l p (Γ.map (fun P => P ∘ f)) (E ∘ f) := by
  have trans (x : X) :
      counter (Γ.map (fun P => P ∘ f)) (E ∘ f) x ↔ counter Γ E (f x) := by
    simp [counter]
  unfold consequence
  rw [full_support hq, full_support hp]
  constructor
  · intro h x hx hcounter
    exact h (f x) (hf.1 x hx) ((trans x).mp hcounter)
  · intro h y hy hcounter
    obtain ⟨x, hx, rfl⟩ := hf.2 y hy
    exact h x hx ((trans x).mpr hcounter)

/-- 只查 A、只查 B 时各自的单点条件概率，输入按式（10）给定。 -/
def hit (r : R) : R := 1 / (3-2*r)

/-- 同一张三盒概率表同时复现两个二分问题的单点及补事件。 -/
def Common (q : R) : Prop :=
  ∃ a b c : R, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧
    a = q ∧ b+c = 1-q ∧ b = q ∧ a+c = 1-q

theorem hit_positive {r : R} (h : r ≤ 1) : 0 < hit r := by
  unfold hit
  rw [Field.div_eq_mul_inv, Field.IsOrdered.lt_mul_inv_iff_mul_lt _ _ (by grind)]
  grind

theorem miss_positive {r : R} (h : r < 1) : 0 < 1 - hit r := by
  have hq : hit r < 1 := by
    unfold hit
    rw [Field.div_eq_mul_inv,Field.IsOrdered.mul_inv_lt_iff_lt_mul _ _ (by grind)]
    grind
  grind

theorem common_iff {r : R} (_hr : 0 ≤ r) (hr' : r ≤ 1) :
    Common (hit r) ↔ r ≤ 1/2 := by
  have hp := hit_positive hr'
  have hhalf : (1/2 : R) < hit r ↔ 1/2 < r := by
    unfold hit
    rw [Field.div_eq_mul_inv (1:R) (3-2*r),
        Field.IsOrdered.lt_mul_inv_iff_mul_lt _ _ (by grind)]
    grind
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,hs,hA,_,hB,_⟩
    grind
  · intro h
    exact ⟨hit r, hit r, 1-hit r-hit r, by grind⟩

theorem before_endpoint {r : R} (h : 1/2 < r) (h1 : r < 1) :
    ¬ Common (hit r) ∧ 0 < hit r ∧ 0 < 1 - hit r := by
  have hlo : 0 ≤ r := by grind
  have hhi : r ≤ 1 := by grind
  rw [common_iff hlo hhi]
  exact ⟨by grind,hit_positive hhi,miss_positive h1⟩

def labels := [true,false]
def binary (q : R) (b : Bool) : R := if b then q else 1-q
def boxes : List (Fin 3) := [0,1,2]
def fine (_ : Fin 3) : R := 1/3
def checkBox (i j : Fin 3) : Bool := decide (j = i)

theorem box_groups (i : Fin 3) : Groups boxes labels (checkBox i) := by
  have hall : ∀ j : Fin 3, Groups boxes labels (checkBox j) := by
    unfold Groups labels boxes checkBox
    decide
  exact hall i

omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem binary_full {q : R} (hp : 0 < q) (hn : 0 < 1-q) :
    ∀ j ∈ labels, 0 < binary q j := by
  intro j _
  cases j
  · exact hn
  · exact hp

theorem miss_zero_iff {r : R} (hr : r ≤ 1) : 1-hit r = 0 ↔ r = 1 := by
  constructor
  · intro h
    by_cases h1 : r < 1
    · have := miss_positive h1
      grind
    · grind
  · intro h
    rw [h]
    unfold hit
    grind

theorem before_same_logic {r : R} (h1 : r < 1) (i : Fin 3)
    (Γ : List (Bool → Prop)) (E : Bool → Prop) :
    consequence labels (binary (hit r)) Γ E ↔
    consequence boxes (fine (R:=R)) (Γ.map (fun P => P ∘ checkBox i)) (E ∘ checkBox i) := by
  have hp : 0 < hit r := hit_positive (by grind)
  apply regrouping _ (binary_full hp (miss_positive h1)) (box_groups i) Γ E
  intro j _
  unfold fine
  grind

/-- 当 1/2 < r < 1，两问无共同概率表，同时各自的可表达后承
    都与逐条测量一致。这里 i 是所查盒的编号；共同概率表只针对前两个查询。 -/
theorem no_table_same_logic {r : R} (h : 1/2 < r) (h1 : r < 1) :
    ¬ Common (hit r) ∧
    ∀ (i : Fin 3) (Γ : List (Bool → Prop)) (E : Bool → Prop),
      consequence labels (binary (hit r)) Γ E ↔
      consequence boxes (fine (R:=R)) (Γ.map (fun P => P ∘ checkBox i)) (E ∘ checkBox i) := by
  exact ⟨(before_endpoint h h1).1, before_same_logic h1⟩

/-- r = 1 时补事件质量精确为零。无前提得出命中在直接二分时成立，
    在逐条测量再合并的解释下不成立。 -/
theorem endpoint (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] (i : Fin 3) :
    let E : Bool → Prop := fun b => b = true
    1-hit (1:R) = 0 ∧
    consequence labels (binary (hit (1:R))) [] E ∧
    ¬ consequence boxes (fine (R:=R)) [] (E ∘ checkBox i) := by
  have h1 : hit (1:R) = 1 := by unfold hit; grind
  have hf : ∀ j ∈ boxes, 0 < fine (R:=R) j := by
    intro j _
    unfold fine
    grind
  dsimp only
  rw [h1]
  refine ⟨by grind, ?_, ?_⟩
  · simp [consequence, labels, mass, counter, binary]
    grind
  · unfold consequence
    rw [full_support hf]
    intro h
    obtain ⟨x,hx,hfalse⟩ := (box_groups i).2 false (by simp [labels])
    exact h x hx (by simp [counter,hfalse])

/-- 四路径例中的 12|3|4。按从零开始的下标将路径 0,1 合在结果 0。 -/
def paths : List (Fin 4) := [0,1,2,3]
def grouped : List (Fin 3) := [0,1,2]
def join12 (i : Fin 4) : Fin 3 :=
  if i.val < 2 then 0 else if i.val = 2 then 1 else 2
def uniform4 (_ : Fin 4) : R := 1/4
def direct3 (j : Fin 3) : R := if j = 0 then 2/3 else 1/6

theorem four_path_example (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] :
    let E : Fin 3 → Prop := fun j => j = 0
    mass paths (uniform4 (R:=R)) (E ∘ join12) = 1/2 ∧
    mass grouped (direct3 (R:=R)) E = 2/3 ∧
    (1/2:R) < 2/3 ∧
    ∀ (Γ : List (Fin 3 → Prop)) (A : Fin 3 → Prop),
      consequence grouped (direct3 (R:=R)) Γ A ↔
      consequence paths (uniform4 (R:=R)) (Γ.map (fun P => P ∘ join12)) (A ∘ join12) := by
  have hf : Groups paths grouped join12 := by
    unfold Groups paths grouped join12
    decide
  have hp : ∀ i ∈ paths, 0 < uniform4 (R:=R) i := by
    intro i _
    unfold uniform4
    grind
  have hq : ∀ j ∈ grouped, 0 < direct3 (R:=R) j := by
    intro j _
    unfold direct3
    split <;> grind
  dsimp only
  refine ⟨?_, ?_, by grind, regrouping hp hq hf⟩
  · simp [mass, paths, uniform4, join12]
    grind
  · simp [mass, grouped, direct3]
    grind

#print axioms full_support
#print axioms support_invariance
#print axioms regrouping
#print axioms common_iff
#print axioms before_endpoint
#print axioms no_table_same_logic
#print axioms miss_zero_iff
#print axioms before_same_logic
#print axioms endpoint
#print axioms four_path_example
end SupportLogic
