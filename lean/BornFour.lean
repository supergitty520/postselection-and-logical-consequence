import FourPaths
import FourBounds
import ResponseTest

/-! Four-dimensional example. We evaluate only the real part of the
success trace, using exact coordinates in the basis 1,ω. -/
open Std Lean.Grind
namespace BornFour
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

inductive Path
  | a | b | c | d
deriving DecidableEq
open Path

/-- ω² = −1 − ω and conjugate(ω) = −1 − ω. -/
def mul (z w : R × R) : R × R :=
  (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1 - z.2*w.2)
def conj (z : R × R) := (z.1-z.2, -z.2)
def re (z : R × R) := z.1 - z.2 / 2

theorem modulus (x y : R) :
    mul (x,y) (conj (x,y)) = (FourPaths.normSq x y, 0) := by
  simp only [mul, conj, FourPaths.normSq, Prod.mk.injEq]
  grind

def phase : Path → R × R
  | a | b => (1,0)
  | c | d => (0,1)

def rhoRe (t : R) (i j : Path) : R :=
  ((1-t)*(if i = j then 1 else 0) +
    t*re (mul (phase i) (conj (phase j)))) / 4

def sum4 (f : Path → R) := f a + f b + f c + f d
def mask (u v w z : R) : Path → R
  | a => u
  | b => v
  | c => w
  | d => z

/-- Coordinate expansion of Re Tr(F P ρ P), every F-entry is 1/4. -/
def born (t u v w z : R) :=
  let m := mask u v w z
  sum4 fun i => sum4 fun j => (1/4)*m i*rhoRe t i j*m j

theorem expand (t u v w z : R) :
    born t u v w z =
      ((1-t)*(u*u + v*v + w*w + z*z) + t*FourPaths.normSq (u+v) (w+z))/16 := by
  simp [born, sum4, mask, rhoRe, phase, mul, conj, re, FourPaths.normSq]
  grind

def bit (x : R) := x = 0 ∨ x = 1
private theorem idem {x : R} (h : bit x) : x*x = x := by unfold bit at h; grind
private theorem count {x y : R} (h : bit x) (k : bit y) :
    x+y = 0 ∨ x+y = 1 ∨ x+y = 2 := by
  unfold bit at h k
  grind
private theorem flip {x : R} (h : bit x) : bit (1-x) := by unfold bit at *; grind

theorem block (t u v w z : R) (hu : bit u) (hv : bit v) (hw : bit w) (hz : bit z) :
    born t u v w z = FourPaths.joint t (u+v) (w+z) := by
  rw [expand, idem hu, idem hv, idem hw, idem hz]
  unfold FourPaths.joint
  grind

theorem every_binary (t u v w z : R) (ht : 0 ≤ t) (hh : t ≤ 1)
    (hu : bit u) (hv : bit v) (hw : bit w) (hz : bit z) :
    let Z := born t u v w z + born t (1-u) (1-v) (1-w) (1-z)
    0 < Z ∧ born t u v w z / Z = (u+v+w+z)/4 := by
  have h1 := FourPaths.selected_probability t (u+v) (w+z) ht hh (count hu hv) (count hw hz)
  have h2 := (FourPaths.all_binary t (u+v) (w+z) ht hh (count hu hv) (count hw hz)).1
  unfold FourPaths.binary at h1 h2
  dsimp only
  rw [block t u v w z hu hv hw hz, block t _ _ _ _ (flip hu) (flip hv) (flip hw) (flip hz),
    show 1-u+(1-v) = 2-(u+v) by grind, show 1-w+(1-z) = 2-(w+z) by grind]
  exact ⟨h2, h1.trans (by grind)⟩

theorem three (t : R) (ht : 0 ≤ t) :
    let Z := born t 1 1 0 0 + born t 0 0 1 0 + born t 0 0 0 1
    0 < Z ∧ born t 1 1 0 0 / Z = (1+t)/(2+t) := by
  dsimp only
  have h : born t 1 1 0 0 = FourPaths.joint t 2 0 := by
    rw [expand]; unfold FourPaths.joint FourPaths.normSq; grind
  have k : born t 0 0 1 0 + born t 0 0 0 1 = 2 * FourPaths.joint t 0 1 := by
    rw [expand, expand]; unfold FourPaths.joint FourPaths.normSq; grind
  have eq : born t 1 1 0 0 + born t 0 0 1 0 + born t 0 0 0 1 =
      FourPaths.joint t 2 0 + 2 * FourPaths.joint t 0 1 := by grind
  rw [eq,h]
  exact FourPaths.compare_three t ht

theorem gram_family (t : R) (ht : 0 ≤ t) (hh : t ≤ 1) :
    FourBounds.psd (1/4) (1/4) (1/4) (1/4) (t/2) (-t/4) (-t/4) (-t/4) (-t/4) (t/2) := by
  intro u v w z
  have hd : 0 ≤ u^2 + v^2 + w^2 + z^2 := by
    have := OrderedRing.sq_nonneg (a:=u)
    have := OrderedRing.sq_nonneg (a:=v)
    have := OrderedRing.sq_nonneg (a:=w)
    have := OrderedRing.sq_nonneg (a:=z)
    grind
  have h₁ := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind) hd
  have h₂ := OrderedRing.mul_nonneg ht (FourPaths.normSq_nonneg (u+v) (w+z))
  unfold FourPaths.normSq at h₂
  grind

theorem observed_rates (t : R) :
    born t 1 1 0 0 + born t 0 0 1 1 = FourPaths.A t ∧
    born t 1 0 1 0 + born t 0 1 0 1 = FourPaths.B t ∧
    born t 1 0 0 1 + born t 0 1 1 0 = FourPaths.C t := by
  obtain ⟨ha,hb,hc⟩ := FourPaths.rates t
  rw [ha,hb,hc]
  simp only [expand, FourPaths.normSq]
  grind

#print axioms modulus
#print axioms expand
#print axioms block
#print axioms every_binary
#print axioms three
#print axioms gram_family
#print axioms observed_rates
end BornFour
