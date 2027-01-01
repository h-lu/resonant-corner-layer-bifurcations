module
public import Resonant.ModePrimitive.Bundle

@[expose] public noncomputable section
namespace Corner.ModeSource
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Rungs (symbol weight_nn weight_sum mass_sum)
open Rayleigh (energy)
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b c r s h C t D A B ε γ δ η ρ : ℝ} {i j n m k l : ℕ} {σ τ : Bool}
  {u w y x : graph S.A} {p q : Meridian.Index} {I K I₁ I₂ : Set Meridian.Index}
  {f g e : Wave} {α β : ℂ} {z : ℤ} {T : Op S}
open ModeCut
open ModePrimitive (shift Far Apart loss loss_nn)
open SlowEnergy (Thin price price_nn angle)
open SlowSup (Angular Controlled Estimates)
open CubicDecay (Bounded Slow)
open Away (Regime Cost Rate)
variable {f₁ g₁ f₂ g₂ : Wave} {ι : Type} {R : Regime ι} {U V W : ι → Wave}
  {N P : ι → ℕ} {Z₀ Z₁ : ι → ℤ} {X₁ X₂ X₃ : ι → ℝ} {d d₁ d₂ : ℤ}
  {Y Y₁ Y₂ : ι → graph S.A} {I₀ K₀ : ι → Set Meridian.Index}

def spin (z : ℤ) (f : Wave) : Wave := fun r x => phase (z*x) * f r x

lemma spin_zero (f : Wave) : spin 0 f = f := by
  funext r x
  simp [spin,Orbit.phase_zero]

lemma spin_cast (n : ℕ) (f : Wave) : spin (n:ℤ) f = CubicDecay.tone n f := by
  funext r x
  simp [spin,CubicDecay.tone]

lemma spin_negative (n : ℕ) (f : Wave) : spin (-(n:ℤ)) f = demodulate n f := by
  funext r x
  simp [spin,demodulate]

lemma spin_rapid (hf : rapidWave f) (z : ℤ) : rapidWave (spin z f) := by
  cases z with
  | ofNat n =>
    rw [show Int.ofNat n = (n:ℤ) from rfl,spin_cast]
    exact CubicDecay.tone_rapid hf _
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1:ℕ):ℤ) from rfl,spin_negative]
    exact WaveBounds.demod_rapid hf _

lemma spin_norm (z : ℤ) (f : Wave) : waveNorm (spin z f) = waveNorm f := by
  cases z with
  | ofNat n =>
    rw [show Int.ofNat n = (n:ℤ) from rfl,spin_cast,CubicDecay.tone_norm]
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1:ℕ):ℤ) from rfl,spin_negative,WaveBounds.same_norm]

lemma spin_dx (hf : rapidWave f) (z : ℤ) :
    dx (spin z f) = shift z • spin z f + spin z (dx f) := by
  funext r x
  refine ((Orbit.phase_deriv (z:ℝ) x).mul (has_dx hf r x)).deriv.trans ?_
  simp only [Complex.ofReal_intCast,spin,ModePrimitive.shift,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,mul_assoc]

lemma spin_mul (z p : ℤ) (f g : Wave) : spin z f * spin p g = spin (z+p) (f*g) := by
  funext r x
  simp only [spin,Pi.mul_apply,Int.cast_add,add_mul,Orbit.phase_add]
  ring

lemma spin_star (z : ℤ) (f : Wave) : star (spin z f) = spin (-z) (star f) := by
  funext r x
  have he (t : ℝ) : star (phase t) = phase (-t) := by
    have ht := Orbit.phase_cancel t
    apply mul_right_cancel₀ (show phase t ≠ 0 from norm_ne_zero_iff.mp (by rw [Orbit.phase_norm]; exact one_ne_zero))
    rw [ht,← Orbit.phase_add,neg_add_cancel,Orbit.phase_zero]
  simp only [spin,Pi.star_apply,star_mul,Int.cast_neg,neg_mul,he]
  exact mul_comm _ _

end Corner.ModeSource
