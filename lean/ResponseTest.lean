import HiddenModel
import FourPaths
import Schur

/-! Six aggregated responses combine the four copies of each oriented
edge type and sign. The response for the matching edge is either 1/2
or 0. Removing the edge by dephasing gives 1/4. -/
open Std Lean.Grind HiddenModel
namespace ResponseTest
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def fits (t : R) : Prop :=
  ∃ rows : List (R × Four R),
    (∀ z ∈ rows, 0 ≤ z.1) ∧ (rows.map Prod.fst).sum = 1 ∧
    (∀ z ∈ rows, ∀ r ∈ [z.2.base, z.2.A, z.2.B, z.2.C, z.2.Dj, z.2.Dk, z.2.Dl],
        0 ≤ r ∧ r ≤ 1) ∧
    total rows Four.base = 1/4 ∧
    total rows Four.A = FourPaths.A t ∧
    total rows Four.B = FourPaths.B t ∧
    total rows Four.C = FourPaths.C t

theorem necessary (t : R) (h : fits t) : t ≤ 1/2 := by
  obtain ⟨rows,hμ,_,_,_,ha,hb,hc⟩ := h
  have ht := triangle rows hμ
  rw [ha,hb,hc] at ht
  exact (FourPaths.threshold t).mp ht

private def first (u : R) (hu : u ≤ 1/2) : Four R where
  base := u
  A := u
  B := 1/4
  C := 1/4
  Dj := 1/4
  Dk := u
  Dl := u
  triA := by grind
  triB := by grind
  triC := by grind
  half := by grind
private def second (u : R) (hu : 0 ≤ u) : Four R where
  base := u
  A := 1/4
  B := u
  C := 1/4
  Dj := u
  Dk := 1/4
  Dl := u
  triA := by grind
  triB := by grind
  triC := by grind
  half := by grind
private def third (u : R) (hu : 0 ≤ u) : Four R where
  base := u
  A := 1/4
  B := 1/4
  C := u
  Dj := u
  Dk := u
  Dl := 1/4
  triA := by grind
  triB := by grind
  triC := by grind
  half := by grind

def table (t : R) : List (R × Four R) :=
  [(4*(Schur.mate t).plus, first (1/2) (by grind)),
   (4*(Schur.mate t).minus, first 0 (by grind)),
   (4*(Schur.cross t).plus, second (1/2) (by grind)),
   (4*(Schur.cross t).minus, second 0 (by grind)),
   (4*(Schur.cross t).plus, third (1/2) (by grind)),
   (4*(Schur.cross t).minus, third 0 (by grind))]

theorem table_rates (t : R) :
    total (table t) Four.base = 1/4 ∧
    total (table t) Four.A = FourPaths.A t ∧
    total (table t) Four.B = FourPaths.B t ∧
    total (table t) Four.C = FourPaths.C t := by
  obtain ⟨ha,hb,hc⟩ := FourPaths.rates t
  rw [ha,hb,hc]
  simp only [table, first, second, third, total, Schur.mate, Schur.cross,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  grind

theorem sufficient (t : R) (ht : 0 ≤ t) (hu : t ≤ 1/2) : fits t := by
  refine ⟨table t, ?_, ?_, ?_, table_rates t⟩
  · intro z hz
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Schur.mate, Schur.cross] <;> grind
  · simp only [table, Schur.mate, Schur.cross, List.map_cons, List.map_nil,
       List.sum_cons, List.sum_nil]
    grind
  · intro z hz r hr
    simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [first, second, third, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> grind

/-- This iff concerns the explicitly specified finite response constraints. -/
theorem fits_iff (t : R) (ht : 0 ≤ t) : fits t ↔ t ≤ 1/2 :=
  ⟨necessary t, sufficient t ht⟩

theorem binary_pass_but_no_fit (t : R) (ht : 1/2 < t) (hu : t ≤ 1) :
    (∀ x y : R, (x = 0 ∨ x = 1 ∨ x = 2) → (y = 0 ∨ y = 1 ∨ y = 2) →
       FourPaths.joint t x y / FourPaths.binary t x y = (x+y)/4) ∧ ¬ fits t := by
  refine ⟨fun x y => FourPaths.selected_probability t x y (by grind) hu, ?_⟩
  intro h
  have := necessary t h
  grind

#print axioms necessary
#print axioms sufficient
#print axioms fits_iff
#print axioms binary_pass_but_no_fit
end ResponseTest
