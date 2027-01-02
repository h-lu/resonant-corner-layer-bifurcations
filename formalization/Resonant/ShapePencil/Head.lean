module
public import Resonant.ShapePencil.Shift

@[expose] public noncomputable section
namespace Corner.ShapePencil
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open ShapeODE (Profile Sector Growing Plane)
open ShapePulse (Light)
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ k : ℝ} {l m n j i : ℕ} {p q : Plane}
  {F G U V : Profile} {X Y : ℝ → Line} {m₀ m₁ : ℤ}
  {A B D W T : Plane → Wave} {d e : Plane → ℂ} {α β : ℂ} {f g w u : Wave}
open ShapeAmp Ripple ShapeFlow
open Harmonics.Amplitude (color)
open Strip (Axis)
open Pencil (Clean)
variable {L Q : ShapeAmp.Action} {a₀ b₀ : Axis}
variable {Z : Entries} {r₀ : Line}

open NormalODE (rd)

/-- Structural information on the coefficient of h in the form matrix. -/
structure Head (I : Set ℝ) (Z : Entries) (X : ℝ → Line) : Prop extends Table I Z where
  diag : ∀ p ∈ Sector I, ∀ i, Function.Odd (Z i i 0 p)
  cross : ∀ p ∈ Sector I, Function.Even (Z 0 1 0 p)
  symm : ∀ p ∈ Sector I, ∀ i j, Z i j 0 p = Z j i 0 p
  tilt : ∀ p ∈ Sector I, ∀ z, Z 1 2 0 p z = z * X p.1 p.2
  smooth : SmoothPeriodic I X

def part (v : Normal) (Z : Entries) (i : Axis) : Profile :=
  ShapePulse.ground v * Z i 0 0 + rd (ShapePulse.ground v) 1 * Z i 1 0

def side (v : Normal) (Z : Entries) (i : Axis) : Profile := ShapePulse.ground v * Z i 2 0

def direct (v : Normal) (Z : Entries) : Profile := part v Z 0 - rd (part v Z 1) 1

lemma parts (v : Normal) (Z : Entries) (i : Axis) (p : Plane) (z : ℝ) :
    part v Z i p z = v.φ z * Z i 0 0 p z + deriv v.φ z * Z i 1 0 p z := by
  simp only [part,Pi.add_apply,Pi.mul_apply,ShapePulse.ground,rd,iteratedDeriv_one]

lemma deriv_odd {g : Line} (he : Function.Even g) : Function.Odd (deriv g) := by
  intro s
  have hh : deriv (fun t => g (-t)) s = deriv g s := by rw [show (fun t => g (-t)) = g from funext he]
  rw [deriv_comp_neg] at hh
  exact neg_eq_iff_eq_neg.mp hh

lemma add_light (ha : Light I F) (hb : Light I G) (ho : IsOpen I) : Light I (F+G) := by
  simpa using ha.sub ((ShapePulse.Light.zero I).sub hb ho) ho

namespace Table
variable (H : Table I Z)
include H

lemma part_ok (hv : Calibrated v) (i : Axis) : Light I (part v Z i) := by
  have hg := ShapePulse.base hv I
  obtain ⟨_,h₀⟩ := H.reg i 0 0
  obtain ⟨_,h₁⟩ := H.reg i 1 0
  exact add_light (hg.mul h₀ H.openSet) ((hg.normal H.openSet).mul h₁ H.openSet) H.openSet

lemma side_ok (hv : Calibrated v) (i : Axis) : Light I (side v Z i) := by
  obtain ⟨_,h⟩ := H.reg i 2 0
  exact (ShapePulse.base hv I).mul h H.openSet

lemma direct_ok (hv : Calibrated v) : Light I (direct v Z) :=
  (H.part_ok hv 0).sub ((H.part_ok hv 1).normal H.openSet) H.openSet

end Table

namespace Head
variable (H : Head I Z X)
include H

lemma part_odd (hv : Calibrated v) (hp : p ∈ Sector I) : Function.Odd (part v Z 0 p) := by
  intro z
  rw [parts,parts,hv.even z,deriv_odd hv.even z,H.diag _ hp 0 z,H.cross _ hp z]
  ring

lemma part_even (hv : Calibrated v) (hp : p ∈ Sector I) : Function.Even (part v Z 1 p) := by
  intro z
  rw [parts,parts,hv.even z,deriv_odd hv.even z,H.symm _ hp 1 0,H.diag _ hp 1 z,H.cross _ hp z]
  ring

lemma direct_odd (hv : Calibrated v) (hp : p ∈ Sector I) : Function.Odd (direct v Z p) := by
  intro z
  simp only [direct,Pi.sub_apply,rd,iteratedDeriv_one,H.part_odd hv hp z,
    deriv_odd (H.part_even hv hp) z]
  ring

lemma side_odd (hv : Calibrated v) (hp : p ∈ Sector I) : Function.Odd (side v Z 2 p) := by
  intro z
  simp only [side,Pi.mul_apply,ShapePulse.ground,hv.even z,H.diag _ hp 2 z,mul_neg]

end Head

end Corner.ShapePencil
