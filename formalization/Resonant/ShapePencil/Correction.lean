module
public import Resonant.ShapePencil.Ground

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

lemma solve_odd (hv : Calibrated v) (ho : IsOpen I) (hf : Light I F)
    (he : ∀ p ∈ Sector I, Function.Odd (F p)) :
    ∃ A, Amp I A ∧ ∀ p ∈ Sector I, radial v (A p) = field F p := by
  have hp (p : Plane) (h : p ∈ Sector I) : OrthogonalLine v.φ (F p) :=
    Envelope.odd hv (hf.toPulse.slice h.1) (fun x => he (p.1,x) ⟨h.1,trivial⟩) p.2
  obtain ⟨U,hu⟩ := ShapePulse.solve hv ho hf.toPulse hp
  refine ⟨_,Amp.wave (hu.decay hv hf.fast),fun p h => ?_⟩
  funext z x
  rw [field,radial_real _ (hu.1.slice h.1),field_at]
  exact congrArg Complex.ofReal ((hu.slice h.1).eq x z)

def dilation (v : Normal) (X : ℝ → Line) (p : Plane) :=
  Envelope.toWave (Envelope.dilation v) * color (X p.1)

lemma dilation_ok (hv : Calibrated v) (ho : IsOpen I) (hx : SmoothPeriodic I X) :
    Amp I (dilation v X) :=
  (Amp.wave (((ShapePulse.base hv I).times ho).times ho)).tint hx ho

lemma Head.dilation_eq (H : Head I Z X) (hv : Calibrated v) (hp : p ∈ Sector I) :
    radial v (dilation v X p) = (2:ℂ) • field (twist v Z) p := by
  rw [dilation,TransportFlow.radial_color _ (Envelope.dilation_rapid hv).rapid]
  funext z x
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,radial_real v (Envelope.dilation_rapid hv),
    Envelope.dilation_eq hv,color,angular,field_at,H.twist_eq hv (show (p.1,x) ∈ Sector I from
      ⟨hp.1,trivial⟩)]
  push_cast
  ring

lemma Head.correction (H : Head I Z X) (hv : Calibrated v) :
    ∃ D, Amp I D ∧ ∀ p ∈ Sector I, radial v (D p) + powers Z 0 p (Ripple.ground v) = 0 := by
  obtain ⟨A,ha,he⟩ := solve_odd hv H.openSet (H.direct_ok hv) (fun _ hp => H.direct_odd hv hp)
  obtain ⟨B,hb,hf⟩ := solve_odd hv H.openSet (H.side_ok hv 2) (fun _ hp => H.side_odd hv hp)
  have h₁ := Amp.scale (Scalar.const (-1)) ha
  have h₂ := Amp.scale (d := fun p => vel p ^ 2) (fun p hp => (H.vel_ok p hp).pow 2) hb
  have ht := dilation_ok hv H.openSet H.smooth
  have h₃ := Amp.scale (d := fun p => -vel p / 2)
    (fun p hp => (H.vel_ok p hp).neg.div_const 2) ht
  refine ⟨_,(h₁.add h₂).add h₃,fun p hp => ?_⟩
  rw [Pi.add_apply,radial_add _ ((h₁.add h₂).rapid hp) (h₃.rapid hp),Pi.add_apply,
    radial_add _ (h₁.rapid hp) (h₂.rapid hp),radial_scale _ (ha.rapid hp),
    radial_scale _ (hb.rapid hp),radial_scale _ (ht.rapid hp),he p hp,hf p hp,H.dilation_eq hv hp,
    H.first hv hp]
  module

theorem Head.system (H : Head I Z X) (hv : Calibrated v) :
    ∃ D, ShapeFlow.System v I (powers Z) D := by
  obtain ⟨D,hd,he⟩ := H.correction hv
  exact ⟨D,hv,⟨(H.powers_ok 0).op,H.openSet,H.pos,hd,he,fun _ hp _ hr => H.shift hv hp hr⟩,
    fun n => (H.powers_ok n).op⟩

theorem Head.series (H : Head I Z X) (hv : Calibrated v) :
    ∃ A e, ShapeFlow.Series v I (powers Z) A e := by
  obtain ⟨_,h⟩ := H.system hv
  exact h.all

end Corner.ShapePencil
