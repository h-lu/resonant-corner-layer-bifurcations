module
public import Resonant.ShapeOrbit.Smooth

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
open ShapeBox (Hub)
open ShapeZone (step momentum)
variable {Y : Terms} {q : Hub}

/-- Physical logarithmic time and shape coordinates, with the integers fixed. -/
def tilt (p : Plane) (y : Plane) : Plane :=
  (p.1*Real.exp y.2,p.2*Real.exp y.1*Real.exp y.2)

def delay (t : ℝ) (y : Plane) := t*Real.exp (-y.2)

def poly (Y : Terms) (n : ℕ) (p : Plane) (t : ℝ) (y : Plane) :=
  Triangular.eval n (delay t y:ℂ) (fun i => Y i (tilt p y))

def observe (W : Plane → Wave) (y : Hub) := action y.2 (rep (W y.1))

def moving (Y : Terms) (n : ℕ) (r : (Plane × ℝ) × Hub) :=
  observe (poly Y n r.1.1 r.1.2) r.2

lemma tilt_smooth : ContDiff ℝ ∞ (Function.uncurry tilt) := by
  unfold Function.uncurry tilt
  fun_prop

lemma delay_smooth : ContDiff ℝ ∞ (Function.uncurry delay) := by
  unfold Function.uncurry delay
  fun_prop

lemma spin_eval {G : ℕ → Wave} (hG : ∀ i, rapidWave (G i)) (n : ℕ) (α : ℂ) (r : Param) :
    action r (rep (Triangular.eval n α G)) =
      Triangular.eval n α (fun i => action r (rep (G i))) := by
  have hL : Truncated.Linear (fun f => action r (rep f)) :=
    ⟨fun hf hg => spin_add hf hg _, fun hf a => spin_smul hf a _⟩
  exact hL.eval hG n α

lemma poly_eq (Y : Terms) (l n : ℕ) (ρ h : ℝ) (y : Plane) :
    poly Y l (ρ,momentum ρ h n) (step ρ n) y =
      ShapeTrial.poly Y l (ρ*Real.exp y.2) (h*Real.exp y.1) n := by
  have ht : delay (step ρ n) y = step (ρ*Real.exp y.2) n := by
    rw [delay,step,step,Real.exp_neg,← mul_inv]
    ring_nf
  have hp : tilt (ρ,momentum ρ h n) y =
      (ρ*Real.exp y.2,momentum (ρ*Real.exp y.2) (h*Real.exp y.1) n) := by
    simp only [tilt,momentum]
    congr 1
    ring
  rw [poly,ShapeTrial.poly,ht,hp]

lemma moving_at (ha : ∀ i, Amp I (Y i)) (ho : IsOpen I) (n : ℕ)
    (r : (Plane × ℝ) × Hub) (hr : tilt r.1.1 r.2.1 ∈ Sector I) :
    ContDiffAt ℝ ∞ (moving Y n) r := by
  let f := fun s : (Plane × ℝ) × Hub => tilt s.1.1 s.2.1
  let g := fun s : (Plane × ℝ) × Hub => (delay s.1.2 s.2.1:ℂ)
  have hf : ContDiff ℝ ∞ f :=
    tilt_smooth.comp ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd))
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp
    (delay_smooth.comp ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)))
  have h (i : ℕ) : ContDiffAt ℝ ∞
      (fun s => g s ^ i • track (Y i) (f s,s.2.2)) r :=
    (hg.contDiffAt.pow i).smul ((track_at (ha i) ho (f r,r.2.2) hr).comp (f := fun s => (f s,s.2.2)) r
      (hf.contDiffAt.prodMk contDiffAt_snd.snd))
  apply (ContDiffAt.sum (s := Finset.range n) (fun i _ => h i)).congr_of_eventuallyEq
  filter_upwards [hf.continuous.continuousAt.eventually ((ShapeODE.opened ho).mem_nhds
    (show f r ∈ Sector I from hr))] with s hs
  exact spin_eval (G := fun i => Y i (f s)) (fun i => (ha i).rapid hs) n (g s) _

end Corner.ShapeOrbit
