module
public import Resonant.Drift.Action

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

def rate (d : Data N) (U : Family N) (h : ℝ) :=
  Virial.drift d U h - (2:ℝ) • Z d U h

def potential (B : Base N) (d : Data N) (U : Family N) (h : ℝ) :=
  sectionAt B (fun t => Z d U (timeH h t))

def near (B : Base N) (d : Data N) (U : Family N) (Φ : RealChart N) (h L T : ℝ) :=
  ∀ᶠ t in 𝓝 (0:ℝ), Slice B d U Φ h L T t

lemma evaluation {F : Family N} (hs : JointAt B F 0) (x : B.d.closed) :
    deriv (fun t => F t x) 0 = deriv (sectionAt B F) 0 x := by
  have he : (fun t => F t x) =ᶠ[𝓝 (0:ℝ)] (fun t => sectionAt B F t x) :=
    hs.represent.mono fun _ hh => hh x
  have hi := (he.iteratedDeriv_eq 1).trans
    (LogBounds.post_linear (ContinuousMap.evalCLM ℝ x) hs.smooth 1)
  simp only [iteratedDeriv_one] at hi
  exact hi

namespace near
variable (s₀ : near B d U Φ h L T₀)
include s₀

lemma slice : Slice B d U Φ h L T₀ 0 := s₀.self_of_nhds

lemma frame : Frame (B := B) h (potential B d U h) (vecD B Φ) Φ.b :=
  s₀.mono fun _ ht => ht.line_at.line.mode.fixed

lemma vector : DifferentiableAt ℝ (vecD B Φ) 0 :=
  s₀.slice.vector_joint.smooth.differentiableAt (by simp)

lemma pot : DifferentiableAt ℝ (potential B d U h) 0 :=
  s₀.slice.potential.smooth.differentiableAt (by simp)

lemma eigen : DifferentiableAt ℝ Φ.b 0 := s₀.slice.frame.1.differentiableAt (by simp)

lemma center : Realizes B (Z d U h) (potential B d U h 0) := by
  intro x
  have he := s₀.slice.potential.represent.self_of_nhds x
  simpa only [timeH,Real.exp_zero,mul_one,potential] using he

lemma scaled : Realizes B (rate d U h)
    (deriv (potential B d U h) 0 - (2:ℝ) • potential B d U h 0) := by
  refine Realizes.sub ?_ (s₀.center.smul _)
  intro x
  unfold Virial.drift logD
  rw [iteratedDeriv_one]
  exact evaluation s₀.slice.potential x

lemma speed :
    deriv Φ.b 0 = 2*Φ.b 0 + PulsePrep.meanSq B.d (rate d U h) (Φ.ψ 0) := by
  have h₁ := s₀.slice.vec_real
  have h₂ := s₀.scaled
  have he := s₀.frame.speed s₀.slice.pos s₀.slice.line_at.unit s₀.vector s₀.pot s₀.eigen
  rw [he,← projected_mean h₁ h₂,Corner.Complement.weighted,Folds.pair_mul,mul_comm (vecD B Φ 0)]

end near

end Corner.Drift
