module
public import Resonant.Orbit.Slots

@[expose] public noncomputable section
namespace Corner.Orbit
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale} {y y₁ : H} {v₀ v₁ : graph S.A}
variable {r r₀ r₁ : Param}

variable {T P : Op S} {D : Param → Op S}
open Strip
variable {F : Plane → ℝ} {i₀ j₀ : Axis} {I : Finset Index}

abbrev Slot (S : Scale) := graph S.A →L[ℂ] H

lemma smooth_adjoint (S : Scale) :
    ContDiff ℝ ∞ (fun L : Slot S => ContinuousLinearMap.adjoint L) :=
  smooth_additive (fun _ _ => map_add _ _ _) ContinuousLinearMap.adjoint.continuous

lemma smooth_square (S : Scale) : ContDiff ℝ ∞ (fun L : Slot S => square L) :=
  smooth_op (smooth_adjoint S) contDiff_id

lemma smooth_span {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] (e : E) : ContDiff ℝ ∞ (fun s : ℂ => s • e) :=
  ((ContinuousLinearMap.toSpanSingleton ℂ e).restrictScalars ℝ).contDiff

lemma smooth_axial (S : Scale) : ContDiff ℝ ∞ (axialOp S) := by
  have hm : ContDiff ℝ ∞ (fun r : Param => Complex.I*r.2) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)
  have hl : ContDiff ℝ ∞ (fun s : ℂ => s • J S.A) :=
    smooth_span (E := Slot S) (J S.A)
  exact contDiff_const.sub (hl.comp hm)

lemma smooth_slot (S : Scale) (i : Axis) : ContDiff ℝ ∞ (rotateSlot S i) := by
  fin_cases i
  · exact contDiff_const
  · exact smooth_axial S
  · exact contDiff_const

lemma smooth_entry (hF : Slab h F) (S : Scale) (i j : Axis) :
    ContDiff ℝ ∞ (rotateEntry S F i j) :=
  smooth_op ((smooth_adjoint S).comp (smooth_slot S i))
    (smooth_op ((mult_smooth hF).comp contDiff_fst) (smooth_slot S j))

lemma smooth_patch (d : Valid M h) (S : Scale) : ContDiff ℝ ∞ (rotatePatch S M h) :=
  ContDiff.sum fun i _ => ContDiff.sum fun j _ => smooth_entry (d.corrected S i j) S i j


end Corner.Orbit
