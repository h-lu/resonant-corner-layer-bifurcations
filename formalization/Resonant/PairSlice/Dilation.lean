module
public import Resonant.EvenSlope.Speed

@[expose] public noncomputable section
namespace Corner.PairSlice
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
variable {A₀ : ChartData B 4} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B 4} {S₀ : ι → Set ℝ}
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
    {P₃ : Feet N 1} {e₁ : ι → Fin 4 → Packet 1} {n₁ m₁ : ι → ℕ}
open LayerMatch
variable {tor : Bool} {o j l' : ℕ} {J₀ : E k →L[ℝ] E k}
    {E₀ : E k → ℝ} {F : E k → E k} {B₁ B₂ : ι → ℝ}
open RayEnergy
variable {Φ Φ' : E k → ℝ} {F' : E k → E k}
variable {G : Source ν₀ Y₀ L₁ ψ β U P₃}
open CenterRank
variable {B₃ B₄ c₀ : ℝ} {D₃ : PairAxes.Two} {D₄ : ι → PairAxes.Two}
    {V₀ : ι → E 4 → E 4} {e₃ : Fin 4 → Packet 1}
open SpatialJet
open PairJet
open MovingJet BlockSpeed

lemma scale_deriv (hf : ContDiff ℝ ∞ F)
    (he : ∀ s : ℝ, ∀ x, F (s • x) = s^3 • F x) (hs : 0 < s) (x : E k) :
    fderiv ℝ F (s • x) = s^2 • fderiv ℝ F x := by
  have h₁ := ((hf.differentiable (by simp) (s • x)).hasFDerivAt.comp x
    (scalar k s).hasFDerivAt)
  have h₂ := (hf.differentiable (by simp) x).hasFDerivAt.const_smul (s^3)
  have hh : F ∘ (s • ·) = s^3 • F := funext (he s)
  rw [hh] at h₁
  ext1 y
  apply smul_right_injective _ hs.ne'
  have h := DFunLike.congr_fun (h₁.unique h₂) y
  rw [ContinuousLinearMap.comp_apply,scalar_apply,map_smul] at h
  dsimp only
  rw [_root_.smul_apply,smul_smul,mul_comm s (s^2),← pow_succ]
  exact h

lemma zero_deriv (D : PairAxes.Two) (B C : ℝ) :
    fderiv ℝ (PairCubic.field D B C) 0 = 0 := by
  have h := scale_deriv (PairCubic.regular D B C) (PairCubic.homogeneous D B C)
    (show (0:ℝ) < 2 by norm_num) 0
  rw [smul_zero] at h
  have hg := sub_eq_zero.mpr h
  rw [← one_smul ℝ (fderiv ℝ _ 0)] at hg
  rw [smul_smul,mul_one,← sub_smul] at hg
  exact (smul_eq_zero.mp hg).resolve_left (by norm_num)

end Corner.PairSlice
