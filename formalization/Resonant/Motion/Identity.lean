module
public import Resonant.Motion.Slope

@[expose] public noncomputable section
namespace Corner.Motion
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Rayleigh
variable {F : ℝ → Op S} {g : Line} {l : Ultrafilter ℝ} {W : ℝ → graph S.A}


lemma slopes {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hd : ContDiffAt ℝ ∞ f h) :
    ∃ d, Tendsto (slope f h) (𝓝[≠] h) (𝓝 d) :=
  ⟨_,hasDerivAt_iff_tendsto_slope.mp (hd.differentiableAt (by simp)).hasDerivAt⟩

lemma slope_energy (F : ℝ → Op S) (u : graph S.A) (h t : ℝ) :
    slope (fun t => energy (F t) u) h t = energy (slope F h t) u := by
  have hs : (t-h)⁻¹ • (F t-F h) u = (((t-h)⁻¹ : ℝ):ℂ) • (F t-F h) u :=
    (IsScalarTower.algebraMap_smul ℂ _ _).symm
  rw [slope_def_module,slope_def_module,smul_eq_mul,energy,energy,energy,smul_apply,hs,
    inner_scale_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,sub_apply,inner_sub_right,Complex.sub_re]

lemma energy_deriv (hd : Tendsto (slope F h) (𝓝[≠] h) (𝓝 T)) (u : graph S.A) :
    HasDerivAt (fun t => energy (F t) u) (energy T u) h := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hc : Continuous (fun A : Op S => A u) := continuous_id.clm_apply continuous_const
  have ht := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ)
    ((hc.tendsto _).comp hd)
  exact ((Complex.continuous_re.tendsto _).comp ht).congr'
    (Eventually.of_forall fun t => (slope_energy F u h t).symm)

lemma energy_scale (T : Op S) (u : graph S.A) (r : ℝ) :
    energy T ((r:ℂ) • u) = r^2 * energy T u := by
  rw [energy,energy,map_smul,inner_scale_right,inner_scale_left,
    Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,sq]

lemma normalized (hu : u ≠ 0) (he : energy T u = a * Rayleigh.mass u) :
    energy T (normalize S u) = period * a := by
  have hp := Meridian.norm_pos (S := S) hu
  rw [Meridian.normalize,energy_scale,he,Rayleigh.mass,div_pow,Real.sq_sqrt positive.le]
  field_simp


end Corner.Motion
