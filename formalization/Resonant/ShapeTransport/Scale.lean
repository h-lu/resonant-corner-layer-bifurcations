module
public import Resonant.ShapeRead.Transfer

@[expose] public noncomputable section
namespace Corner.ShapeTransport
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeODE (Plane Sector)
open ShapeBox (Hub)
open ShapeAmp (Terms Amp)
open ShapeOrbit (observe)
open ShapeRead (Estimate)
variable {K I : Set ℝ} {U : Terms} {A : Plane → Wave} {p q y : Plane}
  {a b h t x z r s c C ρ ε δ κ η γ D : ℝ} {l m n j i k : ℕ}

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {a₀ : X}
    {d : X → Plane → ℂ} {F : X → Plane → Wave}

lemma scaled (hd : ContDiffAt ℝ ∞ (Function.uncurry d) (a₀,0))
    (hf : ContDiffAt ℝ ∞ (fun q : X × Hub => observe (F q.1) q.2) (a₀,0))
    (hr : ∀ᶠ q : X × Hub in 𝓝 (a₀,0), rapidWave (F q.1 q.2.1)) :
    ContDiffAt ℝ ∞ (fun q : X × Hub => observe (d q.1 • F q.1) q.2) (a₀,0) := by
  have he := hd.comp (f := fun q : X × Hub => (q.1,q.2.1)) (a₀,0)
    (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  apply (he.smul hf).congr_of_eventuallyEq
  filter_upwards [hr] with q hq
  exact ShapeOrbit.spin_smul hq _ _

lemma restrict {P : X → Plane → Prop}
    (h : ∀ᶠ q : X × Hub in 𝓝 (a₀,0), P q.1 q.2.1) :
    ∀ᶠ y : Hub in 𝓝 0, P a₀ y.1 :=
  ((continuous_const (y := a₀) |>.prodMk continuous_id).tendsto (0:Hub)).eventually h
end

def flow (p y : Plane) : Plane := (p.1*Real.exp y.1,p.2*Real.exp y.2)

lemma flow_zero (p : Plane) : flow p 0 = p := by simp [flow]

lemma flow_smooth : ContDiff ℝ ∞ (fun q : Plane × Hub => flow q.1 q.2.1) := by
  unfold flow; fun_prop

lemma rapid (ha : Amp I A) (ho : IsOpen I) (hp : p ∈ Sector I) :
    ∀ᶠ q : Plane × Hub in 𝓝 (p,0), rapidWave (A (flow q.1 q.2.1)) := by
  have hr : flow p (0:Hub).1 ∈ Sector I := by change flow p 0 ∈ _; rwa [flow_zero]
  exact ((flow_smooth.continuous.tendsto (p,0)).eventually
    ((ShapeODE.opened ho).mem_nhds hr)).mono fun _ h => ha.rapid h

lemma smooth (ha : Amp I A) (ho : IsOpen I) (hp : p ∈ Sector I) :
    ContDiffAt ℝ ∞ (fun q : Plane × Hub => observe (A ∘ flow q.1) q.2) (p,0) := by
  have hs := flow_smooth.prodMk (contDiff_snd.comp contDiff_snd)
  exact (ShapeOrbit.track_at ha ho (flow p 0,0) (by rwa [flow_zero])).comp
    (f := fun q : Plane × Hub => (flow q.1 q.2.1,q.2.2)) (p,0) hs.contDiffAt

end Corner.ShapeTransport
