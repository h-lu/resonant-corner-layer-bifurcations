module
public import Resonant.ShapeFlow.Input

@[expose] public noncomputable section
namespace Corner.ShapeFlow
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
open ShapeAmp Ripple
open Harmonics.Amplitude (color)
variable {L Q : Action} {W₁ T₁ : Plane → Wave}

namespace Initial
variable (H : Initial v I L D)
include H

lemma freedom (hv : Calibrated v) (he : Scalar I e) :
    Solves v I L 0 (fun p => e p • Ripple.ground v) (fun p => e p • D p) 0 := by
  refine ⟨.scale he (.base hv _),.scale he H.seed,Scalar.const 0,fun _ _ => ?_,fun p hp => ?_⟩
  · rw [radial_scale _ (ground_ok hv),radial_ground hv,smul_zero]
  rw [radial_scale _ (H.seed.rapid hp),H.scale p hp (ground_ok hv),← smul_add,H.cancel p hp,
    smul_zero,Pi.zero_apply,zero_smul,smul_zero,sub_zero,Pi.zero_apply,smul_zero]

lemma transport (hv : Calibrated v) (hr : SmoothPeriodic I X) :
    Solves v I L (fun p => -(Ripple.ground v * color (deriv (X p.1))))
      (fun p => (link p)⁻¹ • (Ripple.ground v * color (X p.1)))
      (fun p => (link p)⁻¹ • (D p * color (X p.1))) 0 := by
  have he := (link_smooth I).inv (fun _ hp => H.nonzero hp)
  have hg := (Amp.base hv I).tint hr H.openSet
  have hd := H.seed.tint hr H.openSet
  refine ⟨.scale he hg,.scale he hd,Scalar.const 0,fun p hp => ?_,fun p hp => ?_⟩
  · rw [radial_scale _ (hg.rapid hp),TransportFlow.radial_color _ (ground_ok hv),
      radial_ground hv,zero_mul,smul_zero]
  rw [radial_scale _ (hd.rapid hp),TransportFlow.radial_color _ (H.seed.rapid hp),
    H.scale p hp (hg.rapid hp),H.shift p hp _ (ShapePulse.smooth hr hp.1),
    ← smul_add,← add_sub_assoc,← add_mul,H.cancel p hp,zero_mul,
    zero_sub,smul_neg,inv_smul_smul₀ (H.nonzero hp),Pi.zero_apply,zero_smul,smul_zero,sub_zero,smul_neg]

lemma single (hv : Calibrated v) (hf : Light I F) :
    ∃ T W d, Solves v I L (field F) T W d := by
  obtain ⟨U,hU,hu⟩ := ShapePulse.projected hv H.openSet hf
  let r := ShapePulse.moments F (ShapePulse.ground v)
  have hr : SmoothPeriodic I r := hf.toPulse.moments (ShapePulse.base hv I).toPulse H.openSet
  have h₁ := H.transport hv (ShapePulse.primitive H.openSet hr)
  have h₂ : Solves v I L (fun p => radial v (field U p) -
        (-(avg (r p.1):ℂ)) • Ripple.ground v)
      0 (fun p => mom p • field U p) (fun p => -(avg (r p.1):ℂ)) := by
    refine ⟨.zero _,.scale (reg I) (.wave hU),(Scalar.avg H.openSet hr).neg,
      fun p _ => ?_,fun p hp => ?_⟩
    · simpa using radial_scale v zero_rapid 0
    rw [Pi.zero_apply,H.toOperator.zero hp,add_zero,radial_scale v ((Amp.wave hU).rapid hp),smul_sub]
  have hs := Solves.add H.toOperator h₂ h₁
  refine ⟨_,_,_,hs.congr ?_⟩
  intro p hp
  exact (TransportFlow.inverse_eq hv (hf.slice hp.1) (hu.slice hp.1)).symm

theorem solve (hv : Calibrated v) (ha : Amp I A) : ∃ T W d, Solves v I L A T W d := by
  induction ha with
  | wave hf => exact H.single hv hf
  | add _ _ h₁ h₂ =>
    obtain ⟨_,_,_,h₁⟩ := h₁
    obtain ⟨_,_,_,h₂⟩ := h₂
    exact ⟨_,_,_,h₁.add H.toOperator h₂⟩
  | scale h _ h₁ =>
    obtain ⟨_,_,_,h₁⟩ := h₁
    exact ⟨_,_,_,h₁.scale H.toOperator h⟩
  | congr _ he ih =>
    obtain ⟨_,_,_,hs⟩ := ih
    exact ⟨_,_,_,hs.congr he⟩

theorem prescribe (hv : Calibrated v) (ha : Amp I A) (hb : Amp I B) (he : Scalar I e) :
    ∃ T W d, Solves v I L A T W d ∧
      ∀ p ∈ Sector I, bracket (Ripple.ground v) (B p + T p) = e p := by
  obtain ⟨T,W,d,hs⟩ := H.solve hv ha
  have h₁ := (Amp.base hv I).pair (hb.add hs.along) H.openSet
  have h₂ := Solves.add H.toOperator hs (H.freedom hv (he.sub h₁))
  rw [add_zero,add_zero] at h₂
  refine ⟨_,_,_,h₂,fun p hp => ?_⟩
  simp only [Pi.add_apply,Pi.sub_apply]
  rw [← add_assoc,Quartic.bracket_add (ground_ok hv)
    (add_rapid (hb.rapid hp) (hs.along.rapid hp)) (smul_rapid (ground_ok hv) _),
    Quartic.bracket_mul (ground_ok hv) (ground_ok hv),TransportFlow.ground_norm hv,mul_one,
    add_sub_cancel]

end Initial

end Corner.ShapeFlow
