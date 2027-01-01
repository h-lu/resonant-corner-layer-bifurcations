module
public import Resonant.BandLeak.Profile

@[expose] public noncomputable section
namespace Corner.BandLeak
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open SurfaceSpec (DataSet bounded)
open SurfaceSpec (μ)
variable {s : DataSet B 1 0 ρ} {q : DataSet B (h^2) V 1} {L M : ℝ} {U : Family N}
variable {A : SurfaceSpec.Expansion s} {E₀ : Finset ℕ} {θ : ℝ} {k : ℕ}
open Real (cos sin)
open scoped Real
open PacketTrace (coeff normSq mode)
open PacketBand (osc principal Amp Phase Regular Divide packet Separates)
variable {J : Set (E N)} {K : Set (E m)} {ξ₀ η₀ : E m}
  {amp S : E m × E N → ℝ} {den : PacketBand.Args (E m) N → ℝ}
variable {L : Bundle B ρ m}

def tail (r : ℝ) := 1/(1+‖r‖)^2

lemma tail_int : Integrable tail := by
  have he := integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := (2:ℝ)) (by simp)
  refine he.congr (Eventually.of_forall fun r => ?_)
  dsimp only [tail]
  rw [Real.rpow_neg (by positivity),Real.rpow_two,one_div]

lemma peak_total (hh : 0 < h) :
    Integrable (peak h) ∧ (∫ t, peak h t) = h * ∫ t, tail t := by
  have he : peak h = fun r => tail (h⁻¹ • (1-r)) := by
    funext t
    rw [peak,tail,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hh,Real.norm_eq_abs,
      abs_sub_comm (1:ℝ) t]
    field_simp
  rw [he]
  refine ⟨(Measure.measurePreserving_sub_left volume (1:ℝ)).integrable_comp_of_integrable
    (tail_int.comp_smul (inv_ne_zero hh.ne')),?_⟩
  rw [integral_sub_left_eq_self (fun r : ℝ => tail (h⁻¹ • r)) volume 1,
    Measure.integral_comp_inv_smul_of_nonneg volume tail hh.le,
    Module.finrank_self,pow_one,smul_eq_mul]

lemma bump_int (m : ℕ) (hh : 0 < h) : Integrable (bump m h) := by
  apply (integrable_indicator_iff measurableSet_closedBall).mpr
  apply ContinuousOn.integrableOn_compact (isCompact_closedBall ..)
  unfold peak
  fun_prop (disch := intros; positivity)

lemma radial (k : ℕ) (hh : 0 < h) :
    (∫ t in Ioi (0:ℝ), t^k * (Iic 2).indicator (peak h) t) ≤
      2^k * (h * ∫ t, tail t) := by
  obtain ⟨hi,he⟩ := peak_total hh
  rw [← he,← integral_const_mul]
  have hp : 0 ≤ᵐ[volume] fun t => (2:ℝ)^k * peak h t :=
    Eventually.of_forall fun _ => mul_nonneg (by positivity) (sq_nonneg _)
  refine le_trans (integral_mono_of_nonneg ?_ (hi.const_mul _).integrableOn ?_)
    (setIntegral_le_integral (hi.const_mul _) hp)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (pow_nonneg (le_of_lt ht) _) (indicator_nonneg (fun _ _ => sq_nonneg _) _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  by_cases hu : t ∈ Iic (2:ℝ)
  · rw [indicator_of_mem hu]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_of_lt ht) hu k) (sq_nonneg _)
  rw [indicator_of_notMem hu,mul_zero]
  exact mul_nonneg (by positivity) (sq_nonneg _)

lemma profile_bound (hm : 0 < m) : ∃ C > 0, ∀ h > 0, Integrable (profile m h) ∧
    (∫ p, profile m h p) ≤ C*h := by
  have he : Module.finrank ℝ (E m) = m := by simp [E]
  have : Nontrivial (E m) := (Module.finrank_pos_iff (R := ℝ)).mp (by rwa [he])
  let M := (m:ℝ) * omega m * 2^(m-1) * ∫ t, tail t
  have hp := WaveDecay.mass_nonneg m
  refine ⟨|M| + WaveDecay.mass m + 1,by positivity,fun h hh => ?_⟩
  have hi := (WaveDecay.integrable_envelope m).const_mul h
  refine ⟨(bump_int m hh).add hi,?_⟩
  have ht : bump m h = fun p : E m => (Iic 2).indicator (peak h) ‖p‖ := by
    funext p
    simp [bump,indicator]
  unfold profile
  rw [integral_add (bump_int m hh) hi,integral_const_mul,ht,integral_fun_norm_addHaar,he,
    nsmul_eq_mul,smul_eq_mul]
  simp only [smul_eq_mul]
  have hr := mul_le_mul_of_nonneg_left (radial (m-1) hh)
    (show 0 ≤ (m:ℝ)*volume.real (ball (0:E m) 1) by positivity)
  have hu := mul_le_mul_of_nonneg_right (le_abs_self M) hh.le
  unfold M omega at hu ⊢
  unfold WaveDecay.mass
  linarith only [hr,hu,hh]

end Corner.BandLeak
