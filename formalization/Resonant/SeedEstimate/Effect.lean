module
public import Resonant.SeedEstimate.Front

@[expose] public noncomputable section
namespace Corner.SeedEstimate
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
   {F G T : Family N} {L : ℕ → Line} {W : Coeff N}
open Shell ShellInvariant
open SeedSeries Velocity
variable {D : Built v (0 : Field N) R} {B : Built v (seed N k I χ) U}
  {H : Built v p U}

variable {C M μ δ : ℝ} {ψ : Field N} {d : Data N} {η : Line}


lemma continuous_change (hN : 2 ≤ N) (hv : Calibrated v) (hk : SeedOK v N k I χ)
    (B : Built v (seed N k I χ) U) (D : Built v (0 : Field N) R) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ContinuousOn (change U R (seed N k I χ) h) (shell N).closed := by
  have hd := seed_geometry hN hk
  have ht := geometry hN
  have hb := B.reference hv hd
  have hr := D.reference hv ht
  obtain ⟨_,_,_,_,he⟩ := Counting.lower hd hb.1 hb.2.2.1
  obtain ⟨_,_,_,_,hf⟩ := Counting.lower ht hr.1 hr.2.2.1
  filter_upwards [he,hf] with h he hf
  exact he.potential.sub hf.potential

lemma continuous_share (hN : 1 ≤ N) (hf : ContinuousOn (F h) (shell N).closed) :
    ContinuousOn (share F h) (shell N).closed := by
  have hq : ContinuousOn quadrupole (shell N).closed :=
    fun _ hx => (quad_smooth (closed_ne hx)).continuousAt.continuousWithinAt
  exact hq.mul (hf.comp (continuous_norm.smul continuous_const).continuousOn
    (fun _ hx => to_pole hN hx))

lemma Rate.mode (hf : Rate (shell N).closed n F) (hd : Geometry ((shell N).mean p))
    (hu : Reference v ((shell N).mean p) (sphere N) U)
    (hc : ∀ᶠ h in 𝓝[>] (0:ℝ), ContinuousOn (F h) (shell N).closed) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ a ψ, Mode ((shell N).mean p) h (U h) a ψ → a ≤ 1 →
      norm₂ (shell N) (F h * ψ) ≤ C*h^n := by
  obtain ⟨P,hP,hb⟩ := hf
  obtain ⟨M,hM,he⟩ := ShellMoment.polynomial hd hu.1 hu.2.2.1 hP.growth
  refine ⟨Real.sqrt M,by positivity,?_⟩
  filter_upwards [hc,hb,he,self_mem_nhdsWithin] with h hc hb he hh a ψ hm ha
  change 0 < h at hh
  have hp := pow_pos hh n
  have ht := he a ψ hm ha ((h^n)⁻¹ • F h) (continuousOn_const.mul hc) (fun x hx => by
    change |(h^n)⁻¹ * F h x| ≤ |P (fast h x)|
    rw [abs_mul,abs_of_pos (inv_pos.mpr hp),abs_of_nonneg (hP.pos _),inv_mul_le_iff₀ hp]
    exact hb _ hx)
  rw [norm₂,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt hM.le,mul_comm M]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (sq_nonneg (h^n)))
  rw [Pairing,← integral_const_mul]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,← mul_pow]
  rw [← mul_assoc (h^n),← mul_assoc (h^n),mul_inv_cancel₀ hp.ne']
  ring


end Corner.SeedEstimate
