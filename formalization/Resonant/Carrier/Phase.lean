module
public import Resonant.Carrier.Derivatives

@[expose] public noncomputable section
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}


lemma harmonic (n : ℕ) : Tone (n:ℝ) 1 (fun x => phase (n*x)) := by
  have he : (fun x => phase (n*x)) = harm n := by
    funext x
    rw [phase,harm,fourier_coe_apply]
    congr 1
    rw [eq_div_iff period_ne]
    unfold period
    push_cast
    ring
  have hd : shift n (fun x => phase (n*x)) = 0 := by
    funext x
    rw [shift,(Orbit.phase_deriv n x).deriv,sub_self]
    rfl
  refine ⟨he.symm ▸ (show Circular (harm n) from ⟨harm_smooth _,harm_periodic _⟩),
    fun x => (Orbit.phase_norm _).le,fun x => ?_,fun x => ?_⟩
  · simp [hd]
  · rw [hd]
    simp [shift]

lemma spin_deriv (hU : ContDiff ℝ ∞ U) :
    deriv (phase ∘ U) = fun x => Complex.I * ((deriv U x:ℝ):ℂ) * phase (U x) := by
  funext x
  have hh := (((hU.differentiable (by simp) x).hasDerivAt.ofReal_comp).const_mul Complex.I).cexp
  simpa only [phase,Function.comp_def,mul_comm (Complex.exp _)] using hh.deriv

lemma spin_second (hU : ContDiff ℝ ∞ U) (x : ℝ) :
    deriv (deriv (phase ∘ U)) x =
      Complex.I * ((deriv (deriv U) x:ℝ):ℂ) * phase (U x) +
        (Complex.I * ((deriv U x:ℝ):ℂ)) * (Complex.I * ((deriv U x:ℝ):ℂ) * phase (U x)) := by
  have hp := Orbit.phase_smooth.comp hU
  have hh := (hp.differentiable (by simp) x).hasDerivAt
  rw [spin_deriv hU] at hh
  have ht := ((contDiff_infty_iff_deriv.mp hU).2.differentiable (by simp) x).hasDerivAt
  rw [spin_deriv hU]
  exact ((ht.ofReal_comp.const_mul Complex.I).mul hh).deriv

lemma spin (hU : ContDiff ℝ ∞ U) (hp : Function.Periodic U period)
    (hd : ∀ x, |deriv U x| ≤ A) (he : ∀ x, |deriv (deriv U) x| ≤ A) :
    Tone 0 (1+A+A*A) (phase ∘ U) := by
  have ha := (abs_nonneg _).trans (hd 0)
  have hr : ∀ x, ‖Complex.I*((deriv U x:ℝ):ℂ)‖ ≤ A := by
    intro x
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact hd x
  have ht (x : ℝ) := factors (hr x) (Orbit.phase_norm (U x)).le
  refine ⟨⟨Orbit.phase_smooth.comp hU,hp.comp _⟩,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · rw [Function.comp_apply,Orbit.phase_norm]
    nlinarith
  · rw [shift_zero,spin_deriv hU]
    nlinarith [ht x]
  rw [shift_zero,shift_zero,spin_second hU]
  have hz : ‖Complex.I*((deriv (deriv U) x:ℝ):ℂ)‖ ≤ A := by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact he x
  exact (norm_add_le ..).trans ((add_le_add (factors hz (Orbit.phase_norm _).le)
    (factors (hr x) (ht x))).trans (by linarith))


end Corner.Carrier
