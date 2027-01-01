module
public import Resonant.ShapeAmp.Data

@[expose] public noncomputable section
namespace Corner.ShapeAmp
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

namespace Amp

lemma linear {P : Plane → Wave → Wave} (ha : Amp I A)
    (hw : ∀ F, Light I F → Amp I (fun p => P p (field F p)))
    (h₁ : ∀ p ∈ Sector I, ∀ {f g}, rapidWave f → rapidWave g → P p (f+g) = P p f + P p g)
    (h₂ : ∀ p ∈ Sector I, ∀ {f}, rapidWave f → ∀ α : ℂ, P p (α • f) = α • P p f) :
    Amp I (fun p => P p (A p)) := by
  induction ha with
  | wave hf => exact hw _ hf
  | add a b i j => exact (i.add j).congr fun p hp => h₁ p hp (a.rapid hp) (b.rapid hp)
  | scale h a i => exact (scale h i).congr fun p hp => h₂ p hp (a.rapid hp) _
  | congr _ he ih => exact ih.congr fun p hp => congrArg (P p) (he hp)

lemma normal (ha : Amp I A) (ho : IsOpen I) : Amp I (fun p => dz (A p)) := by
  refine ha.linear (P := fun _ => dz) ?_ (fun _ _ => Ripple.add_z)
    (fun _ _ => Ripple.smul_z)
  intro F hf
  refine (wave (hf.normal ho)).congr ?_
  intro p hp
  simp only [field,Ripple.dz_real (hf.toPulse.slice hp.1),ShapePulse.deriv_fiber]

lemma angle (ha : Amp I A) (ho : IsOpen I) : Amp I (fun p => dx (A p)) := by
  refine ha.linear (P := fun _ => dx) ?_ (fun _ _ => Ripple.add_x)
    (fun _ _ => Ripple.smul_x)
  intro F hf
  refine (wave (hf.angle ho)).congr ?_
  intro p hp
  simp only [field,Harmonics.dx_real (hf.toPulse.slice hp.1),ShapePulse.angle_fiber (hf.sym 0) hp.1]

lemma mul (ha : Amp I A) (hg : Growing I m₀ G) (ho : IsOpen I) :
    Amp I (fun p => A p * field G p) := by
  refine ha.linear (P := fun p f => f * field G p) ?_ (fun _ _ {_ _} _ _ => add_mul ..)
    (fun _ _ {_} _ _ => smul_mul_assoc ..)
  intro F hf
  refine (wave (hf.mul hg ho)).congr ?_
  intro p _
  funext z x; simp [field,ShapePulse.fiber,Envelope.toWave]

lemma tint (ha : Amp I A) (hr : SmoothPeriodic I X) (ho : IsOpen I) :
    Amp I (fun p => A p * Harmonics.Amplitude.color (X p.1)) :=
  ha.mul (Growing.fixed hr) ho

lemma regular (ha : Amp I A) (ho : IsOpen I) (hp : p ∈ Sector I) (z x : ℝ) :
    ContDiffAt ℝ ∞ (fun w : Plane × Plane => A w.1 w.2.1 w.2.2) (p,z,x) := by
  induction ha with
  | wave h =>
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ (((h.sym 0).reorder hp.1 x z).comp
      (f := fun w : Plane × Plane => (w.1.1,w.2)) (p,z,x) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
  | add _ _ i j => exact i.add j
  | scale h _ i => exact ((h _ hp).comp _ contDiffAt_fst).mul i
  | congr _ he i =>
    apply i.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually ((ShapeODE.opened ho).mem_nhds hp)] with w hw
    rw [he hw]

end Amp

end Corner.ShapeAmp
