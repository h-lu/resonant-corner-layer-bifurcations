module
public import Resonant.Cluster.AmbientWave
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
variable {mode : Bool} {S₀ : ι → Set ℝ} {T₀ : ι → ℝ → Frame B k} {D₀ : ι → ℝ → MatrixR k}
variable {P₀ : ι → ℝ → System B k} {ζ : ι → ComplexAmp k} {ξ₀ : ι → E k} {σ : ι → ℝ}
variable {L₀ P Q₀ : ℝ} {e₀ : ι → ℝ → Fin k → Field N} {Z₀ : ι → ℝ → ComplexAmp k → E N → ℂ}
    {Y₀ : ι → ChartData B k}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {θ : ι → Y} {v₀ : ι → E N}
    {f₀ : ι → Y → X B} {g₀ : ι → Y × E N → ℝ}
    {A₀ : ChartData B k} {ζ₀ : ComplexAmp k} {b₀ : ℝ}
variable (C : Controlled β U c R τ S₀ mode δ T₀ D₀ d L L₀ Y₀)
include C

omit C in
lemma rate_poly {V : Type} [NormedAddCommGroup V] {u : ι → V} (hu : Cost R false u) :
    ∀ᶠ a : ℝ in atTop, ∀ᶠ i in R.l, ‖u i‖ ≤ a * R.h i ^ (-a) := by
  obtain ⟨c,hc,hh⟩ := Variation.Growth.finish hu R.scale
  filter_upwards [eventually_ge_atTop c] with a ha
  filter_upwards [R.scale,hh] with i hi ht
  exact ht.trans (mul_le_mul ha (Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 (neg_le_neg ha))
    (Real.rpow_nonneg hi.1.le _) (hc.le.trans ha))

omit C in
lemma path_poly {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : ι → Y → V}
    (hu : Path R θ false n u) :
    ∀ᶠ a : ℝ in atTop, ∀ᶠ i in R.l, ‖iteratedFDeriv ℝ n (u i) (θ i)‖ ≤ a * R.h i ^ (-a) :=
  rate_poly (hu.iterated n le_rfl)

namespace Controlled
variable (hx : ∀ᶠ i in R.l, ‖ξ₀ i‖ ≤ R.h i ^ L)
include hx

omit C in
lemma real_in : ∀ᶠ i in R.l, ‖realAmp (ξ₀ i)‖ ≤ 2 * R.h i ^ L := by
  filter_upwards [hx] with i hi
  rw [norm_realAmp]
  linarith [norm_nonneg (ξ₀ i)]

lemma real_output (n : ℕ) :
    Path R (fun i => (τ i,ξ₀ i)) false n (fun i => Function.uncurry (Y₀ i).chart.G) := by
  let L₁ := (ContinuousLinearMap.id ℝ ℝ).prodMap (amp k).up
  exact ((C.complex_output (real_in hx) n).pre (σ := fun i => (τ i,ξ₀ i)) L₁).clm (amp k).re

lemma real_spatial (hy : ∀ᶠ i in R.l, v₀ i ∈ B.d.closed) (n : ℕ) :
    Path R (fun i => ((τ i,ξ₀ i),v₀ i)) false n (fun i => spatialR (Y₀ i)) := by
  let L₁ := ((ContinuousLinearMap.id ℝ ℝ).prodMap (amp k).up).prodMap
    (ContinuousLinearMap.id ℝ (E N))
  exact ((C.complex_spatial (real_in hx) hy n).pre (σ := fun i => ((τ i,ξ₀ i),v₀ i)) L₁).clm
    Complex.reCLM
end Controlled


end Corner.Cluster
