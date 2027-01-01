module
public import Resonant.Orbit.Transfer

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

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma smooth_bilinear (B : E →L[ℂ] F →L[ℂ] G) {e : Y → E} {f : Y → F}
    (he : ContDiff ℝ ∞ e) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun r => B (e r) (f r)) :=
  ((B.bilinearRestrictScalars ℝ).contDiff.comp he).clm_apply hf

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
lemma smooth_op {A : Y → F →L[ℂ] G} {B : Y → E →L[ℂ] F}
    (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun r => (A r).comp (B r)) :=
  smooth_bilinear (ContinuousLinearMap.compL ℂ E F G) ha hb

lemma smooth_apply {A : Y → E →L[ℂ] F} {B : Y → E}
    (ha : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun r => A r (B r)) :=
  smooth_bilinear (ContinuousLinearMap.apply ℂ F) hb ha

lemma smooth_apply_at {A : Y → E →L[ℂ] F} {B : Y → E} {r : Y}
    (ha : ContDiffAt ℝ ∞ A r) (hb : ContDiffAt ℝ ∞ B r) :
    ContDiffAt ℝ ∞ (fun u => A u (B u)) r :=
  by
    have hc : ContDiffAt ℝ ∞ (fun t => (A t).restrictScalars ℝ) r :=
      (ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ).contDiff.contDiffAt.comp r ha
    exact hc.clm_apply hb

omit [NormedSpace ℂ E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F] in
lemma smooth_additive {A : E → F} (ha : ∀ u v, A (u+v) = A u + A v) (hc : Continuous A) :
    ContDiff ℝ ∞ A := by
  let B : E →+ F := AddMonoidHom.mk' A ha
  exact (B.toRealLinearMap hc).contDiff
end

theorem solution_smooth (hT : Strong T) (hD : ContDiff ℝ ∞ D) (h₀ : D 0 = T)
    (he : ∀ r, Matches T (D r) r) (hy : Smooth y) (hu : T v₀ = dual S y) :
    Smooth (J S.A v₀) := by
  have hi : (D 0).IsInvertible := h₀.symm ▸ hT.invert
  have hd : ContDiffAt ℝ ∞ (fun r => (D r).inverse) 0 :=
    ((hi.contDiffAt_map_inverse (n := ∞)).restrict_scalars ℝ).comp 0 hD.contDiffAt
  have h : ContDiffAt ℝ ∞ (fun r => J S.A ((D r).inverse (dual S (action r y)))) 0 :=
    ((J S.A).restrictScalars ℝ).contDiff.contDiffAt.comp 0
      (smooth_apply_at hd (((dual S).restrictScalars ℝ).contDiff.contDiffAt.comp 0 hy))
  apply h.congr_of_eventuallyEq
  filter_upwards [hD.continuous.continuousAt.eventually hi.eventually_nhds] with r hr
  exact (he r).solve hT hr hu


end Corner.Orbit
