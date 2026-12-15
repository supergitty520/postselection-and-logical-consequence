import ThreeBoxes
import SupportLogic

/-! Three-box experiment. Matrices are indexed by A, B, C. For a diagonal
projector P we expand Tr(F P ρ P) in coordinates. The mixed preparation has
diagonal 1/3 and off-diagonal r/3. Only tests A and B enter the budget. -/
open Std Lean.Grind
namespace BornThree
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

inductive Box
| A | B | C
deriving DecidableEq
open Box

def sign : Box → R
  | A | B => 1
  | C => -1

def filterEntry (i j : Box) : R := sign i * sign j / 3
def rho (r : R) (i j : Box) := ((1-r)*(if i = j then 1 else 0) + r)/3

def sum3 (f : Box → R) := f A + f B + f C

def mask (a b c : R) : Box → R
  | A => a
  | B => b
  | C => c

def born (r a b c : R) : R :=
  let d := mask a b c
  sum3 fun i => sum3 fun j => filterEntry j i * d i * rho r i j * d j

theorem expand (r a b c : R) :
    born r a b c = ((1-r)*(a*a+b*b+c*c) + r*(a+b-c)*(a+b-c))/9 := by
  simp [born, sum3, mask, rho, filterEntry, sign]
  grind

theorem data (r : R) :
    born r 1 1 1 = (3-2*r)/9 ∧
    born r 1 0 0 = 1/9 ∧ born r 0 1 1 = (2-2*r)/9 ∧
    born r 0 1 0 = 1/9 ∧ born r 1 0 1 = (2-2*r)/9 ∧
    born r 0 0 1 = 1/9 ∧ born r 1 1 0 = (2+2*r)/9 := by
  simp only [expand]
  grind

open SupportLogic ThreeBoxes Classical

def canPay (r D : R) : Prop :=
  Transport (1/3) (1/3) (1/3) (born r 1 1 1)
    (born r 1 0 0) (born r 0 1 1) (born r 0 1 0) (born r 1 0 1) D

def askA (r : R) := born r 1 0 0 / (born r 1 0 0 + born r 0 1 1)
def askB (r : R) := born r 0 1 0 / (born r 0 1 0 + born r 1 0 1)

theorem posteriors (r : R) (hu : r ≤ 1) :
    0 < born r 1 0 0 + born r 0 1 1 ∧ 0 < born r 0 1 0 + born r 1 0 1 ∧
    askA r = hit r ∧ askB r = hit r := by
  obtain ⟨_,a,ac,b,bc,_⟩ := data r
  unfold askA askB hit
  rw [a,ac,b,bc]
  have h1 : (0:R) < 3-2*r := by grind
  have h2 : (0:R) < 1/9+(2-2*r)/9 := by grind
  have x := Field.mul_inv_cancel (show (3-2*r) ≠ 0 by grind)
  have y := Field.mul_inv_cancel (show 1/9+(2-2*r)/9 ≠ 0 by grind)
  rw [Field.div_eq_mul_inv (1/9) (1/9+(2-2*r)/9),Field.div_eq_mul_inv 1 (3-2*r)]
  grind

theorem budget_iff (r D : R) (hr : 0 ≤ r) (hu : r ≤ 1) :
    canPay r D ↔ larger 0 ((2*r-1)/9) ≤ D := by
  obtain ⟨g,a,ac,b,bc,_⟩ := data r
  unfold canPay
  rw [g,a,ac,b,bc]
  exact white_noise_iff r D hr hu

theorem common_iff_zero (r : R) (hr : 0 ≤ r) (hu : r ≤ 1) :
    (askA r = askB r ∧ Common (askA r)) ↔ canPay r 0 := by
  obtain ⟨_,_,ha,hb⟩ := posteriors r hu
  rw [ha,hb,common_iff hr hu,budget_iff r 0 hr hu]
  unfold larger
  split <;> grind

/-- On the open interval, the transport cost is strictly positive, there is
no common table, and all jointly expressible entailments agree. For i=0 or 1
the binary probabilities are precisely the ones computed for A and B. -/
theorem separation (r : R) (hl : 1/2 < r) (hu : r < 1) :
    askA r = askB r ∧ ¬ Common (askA r) ∧
    (∀ D, canPay r D ↔ (2*r-1)/9 ≤ D) ∧ 0 < (2*r-1)/9 ∧
    ∀ (i : Fin 3), (i = 0 ∨ i = 1) →
      ∀ (Γ : List (Bool → Prop)) (E : Bool → Prop),
        (consequence labels (binary (askA r)) Γ E ↔
         consequence boxes (fine (R:=R)) (Γ.map (fun P => P ∘ checkBox i)) (E ∘ checkBox i)) := by
  obtain ⟨_,_,ha,hb⟩ := posteriors r (by grind)
  obtain ⟨hc,hs⟩ := no_table_same_logic hl hu
  rw [ha,hb]
  refine ⟨rfl,hc,?_,by grind,fun i _ => hs i⟩
  intro D
  rw [budget_iff r D (by grind) (by grind)]
  unfold larger
  split <;> grind

theorem example_three_quarters :
    askA (3/4 : R) = 2/3 ∧ askB (3/4 : R) = 2/3 ∧
    ¬ Common (askA (3/4 : R)) ∧
    (∀ D : R, canPay (3/4) D ↔ 1/18 ≤ D) ∧
    1 - askA (3/4 : R) = 1/3 := by
  obtain ⟨_,_,a,b⟩ := posteriors (3/4 : R) (by grind)
  obtain ⟨_,hc,hD,_⟩ := separation (3/4 : R) (by grind) (by grind)
  refine ⟨?_,?_,hc,?_,?_⟩
  · rw [a]; unfold hit; grind
  · rw [b]; unfold hit; grind
  · intro D; rw [hD]; grind
  · rw [a]; unfold hit; grind

#print axioms expand
#print axioms data
#print axioms posteriors
#print axioms budget_iff
#print axioms common_iff_zero
#print axioms separation
#print axioms example_three_quarters
end BornThree
