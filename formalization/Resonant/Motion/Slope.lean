module
public import Resonant.Motion.Limit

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


lemma ray_diff (hu : P.Eigen a u) (hw : Mode T b w) :
    ⟪u,(T-P.T) w⟫_ℂ = ((b-a:ℝ):ℂ) * ⟪J S.A u,J S.A w⟫_ℂ := by
  rw [sub_apply,inner_sub_right,show T w = _ from hw,inner_scale_right,dual_pair,
    eigen_left hu,Complex.ofReal_sub,sub_mul]

lemma quotient (he : F h = P.T) (hu : P.Eigen (g h) u) (hw : Mode (F t) (g t) w) :
    ⟪u,slope F h t w⟫_ℂ = (slope g h t:ℂ) * ⟪J S.A u,J S.A w⟫_ℂ := by
  have hs : (t-h)⁻¹ • (F t-P.T) w = (((t-h)⁻¹ : ℝ):ℂ) • (F t-P.T) w :=
    (IsScalarTower.algebraMap_smul ℂ _ _).symm
  rw [slope_def_module,slope_def_module,he,smul_apply,smul_eq_mul,
    Complex.ofReal_mul,hs,inner_scale_right,ray_diff hu hw,mul_assoc]

lemma slope_vector (he : F h = P.T) (hf : ContinuousAt F h)
    (hd : Tendsto (slope F h) (𝓝[≠] h) (𝓝 T)) (hg : HasDerivAt g a h)
    (hw : ∀ᶠ t in 𝓝 h, ∃ w, ‖w‖ = 1 ∧ Mode (F t) (g t) w) :
    ∃ u, ‖u‖ = 1 ∧ P.Eigen (g h) u ∧ energy T u = a * Rayleigh.mass u := by
  let l := Ultrafilter.of (𝓝[≠] h)
  have hl : (l : Filter ℝ) ≤ 𝓝[≠] h := Ultrafilter.of_le _
  have hn := hl.trans nhdsWithin_le_nhds
  let W := fun t => if H : ∃ w, ‖w‖ = 1 ∧ Mode (F t) (g t) w then H.choose else 0
  have hv : ∀ᶠ t in l, ‖W t‖ = 1 ∧ Mode (F t) (g t) (W t) := by
    filter_upwards [hw.filter_mono hn] with t ht
    rw [show W t = ht.choose from dite_eq_left ht]
    exact ht.choose_spec
  have ht : Tendsto F l (𝓝 P.T) := by rw [← he]; exact hf.tendsto.mono_left hn
  obtain ⟨u,ht',hn',hu⟩ := cluster ht (hg.continuousAt.tendsto.mono_left hn) hv
  have ha := hd.mono_left hl
  have hb := (hasDerivAt_iff_tendsto_slope.mp hg).mono_left hl
  have hp := (Complex.continuous_ofReal.tendsto _).comp hb
  have hj := ((J S.A).continuous.tendsto _).comp ht'
  have h₁ := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) (applied ha ht')
  have h₂ := hp.mul ((tendsto_const_nhds (x := J S.A u)).inner (𝕜 := ℂ) hj)
  have hq : ⟪u,T u⟫_ℂ = (a:ℂ)*⟪J S.A u,J S.A u⟫_ℂ :=
    tendsto_nhds_unique (h₁.congr' (hv.mono fun _ hi => quotient he hu hi.2)) h₂
  exact ⟨u,hn',hu,by rw [energy,hq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Rayleigh.mass_eq]⟩

end Corner.Motion
