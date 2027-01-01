module
public import Resonant.ModeSource.Shift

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

lemma step (H : ModePrimitive.Primitive S I z f g) (he : rapidWave e) :
    bracket f (spin z e) = -bracket g (spin z (dx e)) := by
  have ht := spin_rapid he z
  have hw := Words.skew .angle H.smooth ht
  change bracket (dx g) (spin z e) + bracket g (dx (spin z e)) = 0 at hw
  rw [H.dx_eq,spin_dx he,Compass.left_add H.rapid (smul_rapid H.smooth _) ht,
    Compass.left_mul H.smooth ht,ModePrimitive.conjugate,Quartic.bracket_add H.smooth
      (smul_rapid ht _) (spin_rapid (dx_rapid he) z),Quartic.bracket_mul H.smooth ht] at hw
  linear_combination hw

lemma transfer (hw : w ∈ spanModes S I) (ha : Far I z D) (hp : 0 < D)
    (he : rapidWave e) (M : Cylinder) (h : ℝ) :
    ∃ y ∈ spanModes S I, normE M h y ≤ D⁻¹ * normE M h w ∧
      ⟪J S.A w,rep (spin z e)⟫_ℂ = -⟪J S.A y,rep (spin z (dx e))⟫_ℂ := by
  obtain ⟨f,g,H,rfl⟩ := ModePrimitive.integral hw ha hp
  refine ⟨_,H.support,H.reduce ha hp M h,?_⟩
  rw [J_lift,J_lift,(read (Meridian.mem H.rapid)).scalar (read (Meridian.mem (spin_rapid he z))),
    (read (Meridian.mem H.smooth)).scalar (read (Meridian.mem (spin_rapid (dx_rapid he) z))),
    step H he,mul_neg]

lemma rep_norm (hf : rapidWave f) : ‖rep f‖ = Real.sqrt period * waveNorm f := by
  rw [(read (Meridian.mem hf)).normalized,mul_div_cancel₀ _
    (Real.sqrt_pos.mpr Meridian.positive).ne']

lemma finite_test (hw : w ∈ spanModes S I) (ha : Far I z D) (hp : 0 < D)
    (he : rapidWave e) (M : Cylinder) (h : ℝ) (k : ℕ) :
    ‖⟪J S.A w,rep (spin z e)⟫_ℂ‖ ≤
      (D⁻¹)^k * Real.sqrt period * waveNorm (angle k e) * normE M h w := by
  induction k generalizing w e with
  | zero =>
    rw [pow_zero,one_mul,angle,Function.iterate_zero_apply]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [rep_norm (spin_rapid he z),spin_norm,mul_comm]
    exact mul_le_mul_of_nonneg_left (mass_le ..)
      (mul_nonneg (Real.sqrt_nonneg _) (Quartic.wave_nonneg _))
  | succ k ih =>
    obtain ⟨y,hy,hb,ht⟩ := transfer hw ha hp he M h
    have hh := Quartic.wave_nonneg (angle k (dx e))
    rw [ht,norm_neg]
    refine (ih hy (dx_rapid he)).trans ?_
    refine (mul_le_mul_of_nonneg_left hb (show
      0 ≤ (D⁻¹)^k * Real.sqrt period * waveNorm (angle k (dx e)) by positivity)).trans_eq ?_
    simp only [angle,Function.iterate_succ_apply]
    ring

theorem outside (hw : w ∈ band S I) (ha : Far I z D) (hp : 0 < D)
    (he : rapidWave e) (M : Cylinder) (h : ℝ) (k : ℕ) :
    ‖⟪J S.A w,rep (spin z e)⟫_ℂ‖ ≤
      (D⁻¹)^k * Real.sqrt period * waveNorm (angle k e) * normE M h w :=
  extend hw (P := fun y => ‖⟪J S.A y,rep (spin z e)⟫_ℂ‖ ≤
    (D⁻¹)^k * Real.sqrt period * waveNorm (angle k e) * normE M h y)
    (isClosed_le ((J S.A).continuous.inner continuous_const).norm
      (continuous_const.mul (normE_cont M h))) fun _ hy => finite_test hy ha hp he M h k

end Corner.ModeSource
