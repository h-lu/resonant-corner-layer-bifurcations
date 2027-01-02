module
public import Resonant.Meridian.Correction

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


abbrev Plane := ℝ × ℝ
abbrev Param := Plane × ℝ

lemma phase_zero : phase 0 = 1 := by simp [phase]
lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase,Complex.ofReal_add,mul_add,Complex.exp_add]
  rfl

lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase,mul_comm]
  exact Complex.norm_exp_ofReal_mul_I x

lemma phase_cancel (x : ℝ) : star (phase x) * phase x = 1 := by
  have h := Strip.sesq_diag (phase x)
  rw [phase_norm] at h
  simpa only [sesq,one_pow,Complex.ofReal_one] using h

lemma phase_smooth : ContDiff ℝ ∞ phase :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

lemma phase_deriv (a z : ℝ) :
    HasDerivAt (fun t => phase (a*t)) (Complex.I*a * phase (a*z)) z := by
  have h := ((((hasDerivAt_id' z).const_mul a).ofReal_comp).const_mul Complex.I).cexp
  simpa only [phase,mul_one,mul_comm (Complex.exp _)] using h

lemma phase_it (a : ℝ) (i : ℕ) :
    iteratedDeriv i (fun t => phase (a*t)) = fun z => (Complex.I*a)^i * phase (a*z) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ,ih]
    funext z
    rw [((phase_deriv a z).const_mul ((Complex.I*a)^i)).deriv,pow_succ,← mul_assoc]

def oscillate (a : ℝ) : Wave := fun z _ => phase (a*z)

lemma oscillate_smooth (a : ℝ) : ContDiff ℝ ∞ (Function.uncurry (oscillate a)) :=
  phase_smooth.comp (contDiff_const.mul contDiff_fst)

lemma oscillate_bounded (a : ℝ) : Meridian.Bounds (oscillate a) 0 := by
  apply Meridian.projection (d := fun t => phase (a*t)) (ContinuousLinearMap.fst ℝ ℝ ℝ)
    (phase_smooth.comp (contDiff_const.mul contDiff_id))
  intro i
  refine ⟨‖Complex.I*a‖^i+1,by positivity,fun z x => ?_⟩
  change _ * ‖iteratedFDeriv ℝ i (fun t => phase (a*t)) z‖ ≤ _
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,phase_it,norm_mul,norm_pow,phase_norm,
    pow_zero,one_mul,mul_one]
  exact le_add_of_nonneg_right zero_le_one

lemma modulate_rapid (hf : rapidWave f) (a : ℝ) : rapidWave (oscillate a * f) := by
  rw [mul_comm]
  exact ⟨hf.1.mul (oscillate_smooth a),fun z => (hf.2.1 z).mul (fun _ => rfl),
    fun i j => (bounds hf j).mul (oscillate_bounded a) hf.1 (oscillate_smooth a) i⟩


end Corner.Orbit
