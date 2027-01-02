module
public import Resonant.PairScale.Uniform

@[expose] public noncomputable section
namespace Corner.EvenSlope
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var
  shrink_fst inv_power)
open LogBounds (ref)
variable {F₀ : ι → Frame B k} {M₀ : ι → MatrixR k} {l : ι → Cluster.Levels k}
  {d : ℝ}

open CenterMotion
variable {M' : ℕ} {θ H T' J' L' P A' : ℝ}
    {ν₀ : Normal} {Y₀ : Cylinder} {L₁ : Corner.Levels} {ψ : Traveling}
    {P₃ : Feet N 1} {e₁ : ι → Fin k → Packet 1} {n₁ m₁ : ι → ℕ}
open LayerMatch
variable {tor : Bool} {o j l' : ℕ} {J₀ : E k →L[ℝ] E k}
    {E₀ : E k → ℝ} {F : E k → E k} {B₁ B₂ : ι → ℝ}
open RayEnergy
variable {Φ Φ' : E k → ℝ} {F' : E k → E k}
variable {G : Source ν₀ Y₀ L₁ ψ β U P₃}
open CenterRank
open LevelDrift ReverseTransfer
variable {σ : Bool}
open EndGraph SpatialJet
variable {F₁ : ι → ℝ → Frame B k} {M₁ : ι → ℝ → MatrixR k}
    {Z₁ : ι → E k → E k} {p' : ℝ}
open JetEnergy
variable {P₀ : Cluster.System B k}
open BlockSpeed
variable {W₁ : ℝ → E k → E k} {Q₁ : E k → E k} {d₀ : ℝ}
open RadialJet
open MovingJet
variable {Z₂ : Type} [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    {Z₃ : Type} [NormedAddCommGroup Z₃] [NormedSpace ℝ Z₃] {Q₂ : Z₂ → Z₃} {x₂ : Z₂}

lemma reflection (hs : ∀ x ∈ closedBall (0:Z₂) r, ContDiffAt ℝ ∞ Q₂ x)
    (hb : ∀ x ∈ closedBall (0:Z₂) r, ‖iteratedFDeriv ℝ 2 Q₂ x‖ ≤ a)
    (ha : 0 ≤ a) (hx : ‖x₂‖ ≤ r) :
    ‖(Q₂ x₂ + Q₂ (-x₂)) - (Q₂ 0 + Q₂ 0)‖ ≤
      a * (r+r) * ‖x₂‖ := by
  let D := Q₂
  let S := closedBall (0:Z₂) r
  have hc : Convex ℝ S := convex_closedBall _ _
  have h₁ (x : Z₂) (h : x ∈ S) : ContDiffAt ℝ ∞ D x := hs x h
  have h₂ (x : Z₂) (h : x ∈ S) : ContDiffAt ℝ ∞ (fderiv ℝ D) x :=
    (h₁ x h).fderiv_right (by simp)
  have h₃ (x : Z₂) (h : x ∈ S) : ‖fderiv ℝ (fderiv ℝ D) x‖ ≤ a := by
    unfold D
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact hb x h
  have hn (x : Z₂) (h : x ∈ S) : -x ∈ S := by simpa [S] using h
  have hd (x : Z₂) (h : x ∈ S) :
      HasFDerivAt (fun y => D y + D (-y)) (fderiv ℝ D x - fderiv ℝ D (-x)) x := by
    have hg := ((h₁ (-x) (hn x h)).differentiableAt (by simp)).hasFDerivAt.comp x
      (hasFDerivAt_id (𝕜 := ℝ) x).neg
    have ht := ((h₁ x h).differentiableAt (by simp)).hasFDerivAt.add hg
    rw [sub_eq_add_neg]
    simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.comp_id,sub_eq_add_neg] using! ht
  have he (x : Z₂) (h : x ∈ S) : ‖fderiv ℝ D x - fderiv ℝ D (-x)‖ ≤ a*(r+r) := by
    have hu := hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun y hy => (h₂ y hy).differentiableAt (by simp)) h₃ (hn x h) h
    have hv : ‖x‖ ≤ r := by simpa [S] using h
    exact hu.trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (by rw [norm_neg]; gcongr)) ha)
  have ht := hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun y hy => (hd y hy).differentiableAt)
    (fun y hy => by rw [(hd y hy).fderiv]; exact he y hy)
    (mem_closedBall_self ((norm_nonneg _).trans hx)) (show x₂ ∈ S by simpa [S])
  rwa [neg_zero,sub_zero] at ht

end Corner.EvenSlope
