module
public import Resonant.ShapeOrbit.Uniform

@[expose] public noncomputable section
namespace Corner.ShapeOrbit
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeODE (Plane Profile Sector Growing joint)
open ShapePulse (Light Pulse)
open ShapeAmp
open Orbit (Param action)
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ k : ℝ} {l m n j i : ℕ} {p : Plane}
  {F G U V : Profile} {m₀ : ℤ} {B : ShapeStrip.Block v P}
  {A E : Plane → Wave} {α β : ℂ} {f g w u : Wave} {d : Plane → ℂ}

def track (A : Plane → Wave) (y : Plane × Param) := action y.2 (rep (A y.1))

lemma track_field (hf : Pulse I F) (ho : IsOpen I) (p : Plane × Param) (hp : p.1 ∈ Sector I) :
    ContDiffAt ℝ ∞ (track (field F)) p := by
  obtain ⟨G,hg,he⟩ := extend hf ho hp.1
  let a := fun q : Plane × Param => ((q.1.1,q.2.1),q.2.2)
  have ha : ContDiff ℝ ∞ a := by unfold a; fun_prop
  apply ((sample_smooth hg).comp ha).contDiffAt.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.fst.eventually he] with q hq
  have hh : field F q.1 = field G (q.1.1,0) := by
    funext z x
    simp only [field,Envelope.toWave,ShapePulse.fiber,hq x]
  rw [track,hh]
  rfl

lemma spin_add (hf : rapidWave f) (hg : rapidWave g) (r : Param) :
    action r (rep (f+g)) = action r (rep f) + action r (rep g) := by
  rw [← ((Meridian.read (Meridian.mem hf)).add (Meridian.read (Meridian.mem hg))).val,map_add]

lemma spin_smul (hf : rapidWave f) (α : ℂ) (r : Param) :
    action r (rep (α • f)) = α • action r (rep f) := by
  rw [← ((Meridian.read (Meridian.mem hf)).smul α).val,map_smul]

lemma track_at (ha : Amp I A) (ho : IsOpen I) (p : Plane × Param) (hp : p.1 ∈ Sector I) :
    ContDiffAt ℝ ∞ (track A) p := by
  have he : ∀ᶠ q : Plane × Param in 𝓝 p, q.1 ∈ Sector I :=
    continuousAt_fst.eventually ((ShapeODE.opened ho).mem_nhds hp)
  induction ha with
  | wave hf => exact track_field hf.toPulse ho p hp
  | add h₁ h₂ ih₁ ih₂ =>
    apply (ih₁.add ih₂).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    exact spin_add (h₁.rapid hq) (h₂.rapid hq) _
  | scale hd h ih =>
    apply (((hd _ hp).comp (f := Prod.fst) p contDiffAt_fst).smul ih).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    exact spin_smul (h.rapid hq) _ _
  | congr _ hh ih =>
    apply ih.congr_of_eventuallyEq
    filter_upwards [he] with q hq
    rw [track,track,hh hq]

end Corner.ShapeOrbit
