module
public import Resonant.AngularTest.Local

@[expose] public noncomputable section
namespace Corner.AngularLimit
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d₀ A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
open SmallBand
open Carrier (Circular)
variable {U V : Wave} {F G : Line} {d d₁ d₂ : ℝ → ℂ} {e e₁ e₂ : Meridian.H}
open GroundSlice
open SmallEnergy
variable {u' w' w'' f' : graph S.A} {R : Strip.Field}
open AngularCut
variable {L₀ R₀ R₁ r₀ r₁ T₀ E₀ : ℝ}
open AngularTest
variable {r₂ : ℝ} {seq : ℕ → ℝ → ℂ}

lemma lp (hd : Continuous d) (a b : ℝ) : MemLp d 2 (volume.restrict (Ioc a b)) :=
  (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mpr
    ((hd.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

lemma integral_sq (hd : Continuous d) (hab : a ≤ b) :
    ‖∫ x in a..b, d x‖^2 ≤ (b-a) * ∫ x in a..b, ‖d x‖^2 := by
  let p : ℝ → ℂ := fun _ => 1
  have hp : Continuous p := continuous_const
  have ht := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) ((lp hp a b).toLp p) ((lp hd a b).toLp d)) 2
  rw [aux_inner,mul_pow,aux_norm,aux_norm] at ht
  simp only [p,star_one,one_mul,norm_one,one_pow,← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const,smul_eq_mul,mul_one] at ht
  exact ht

lemma increment (hd : Circular d) (he : (∫ x in (0:ℝ)..period, ‖deriv d x‖^2) ≤ A^2)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ period) :
    ‖d b - d a‖^2 ≤ (b-a) * A^2 := by
  have ht := hd.first.smooth.continuous
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hd.diff x).hasDerivAt)
    (ht.intervalIntegrable _ _)]
  apply (integral_sq ht hab).trans
  exact mul_le_mul_of_nonneg_left ((intervalIntegral.integral_mono_interval ha hab hb
    (Eventually.of_forall fun x => sq_nonneg ‖deriv d x‖) ((ht.norm.pow 2).intervalIntegrable _ _)).trans
    he) (sub_nonneg.mpr hab)

lemma modulus (hd : Circular d) (he : (∫ x in (0:ℝ)..period, ‖deriv d x‖^2) ≤ A^2)
    (ha : a ∈ Icc 0 period) (hb : b ∈ Icc 0 period) :
    dist (d a) (d b) ^ 2 ≤ dist a b * A^2 := by
  rcases le_total a b with hl|hl
  · rw [dist_comm,dist_eq_norm,Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl)]
    exact increment hd he ha.1 hl hb.2
  rw [dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hl)]
  exact increment hd he hb.1 hl ha.2

end Corner.AngularLimit
