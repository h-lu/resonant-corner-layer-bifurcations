module
public import Resonant.Drift.Identity

@[expose] public noncomputable section
namespace Corner.Drift
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}

open RefBuild
def adjustedRate (p : Pulses N) (d : Data N) (A₀ : Past N) (i : ℕ) (r : Controls) :=
  rate (p.dataAt d r) (adjusted p d A₀ i r) (p.H i)

lemma expression (d : Data N) (hh : 0 < h)
    (hf : DifferentiableAt ℝ (fun t => U t x) h) :
    rate d U h x = 2 * logD 1 (fun t => U t x) h / h - 3 * Corner.Z d U h x := by
  have he := log_Z d hh hf
  have hl : logs 1 (U - fixed d.m) h x = logD 1 (fun t => U t x) h := by
    simp only [logs,Pi.sub_apply,fixed]
    rw [log_one (hf.sub_const _),log_one hf,(hf.hasDerivAt.sub_const _).deriv]
  rw [hl] at he
  rw [rate,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Virial.drift,he]
  ring

lemma log_offset (ha : ContDiffAt ℝ ∞ χ h) (hb : ContDiffAt ℝ ∞ η h)
    (he : χ =ᶠ[𝓝 h] fun t => η t + (a + w t)) :
    logD 1 χ h = logD 1 η h + logD 1 w h := by
  have hz : w =ᶠ[𝓝 h] fun t => χ t - η t - a := he.mono fun t ht => by dsimp only; rw [ht]; ring
  have hc : ContDiffAt ℝ ∞ (fun _ : ℝ => a) h := contDiffAt_const
  rw [log_congr hz,log_sub (ha.sub hb) hc,log_sub ha hb,log_one
    (differentiableAt_const _),deriv_const]
  ring

lemma offset (q : PulsePrep.Stage v d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hV : ContDiffAt ℝ ∞ (Function.uncurry V) (p.H i,x)) (hx : x ∈ d.closed)
    (r : Controls) :
    adjustedRate p d A₀ i r x - rate d V (p.H i) x = 2 / p.H i *
      (logD 1 (fun t => W₀ i r t x) (p.H i) - 3 * W₀ i r (p.H i) x) := by
  have hh := q.built.1
  have hs : ContDiffAt ℝ ∞ (joint (A₀ i r)) (p.H i,x) :=
    (((q.past i).small _ (PulsePrep.middle hh i)).1 r).2 _ hx
  have h₁ : ContDiffAt ℝ ∞ (fun t => adjusted p d A₀ i r t x) (p.H i) := by
    rw [Annulus.adjusted_eq]
    exact (at_h hs).add contDiffAt_const
  have h₂ := at_h (f := V) hV
  have he := log_offset h₁ h₂ (a := Annulus.total p r x) (w := fun t => W₀ i r t x)
    ((q.past.identity i (PulsePrep.middle hh i) r).mono fun t ht => congrFun ht x)
  have hp := Slow.potential_eq q.past hh i r x
  rw [Slow.frozen] at hp
  rw [adjustedRate,expression _ (hh.1 i) (h₁.differentiableAt (by simp)),
    expression _ (hh.1 i) (h₂.differentiableAt (by simp)),he,hp]
  ring


end Corner.Drift
