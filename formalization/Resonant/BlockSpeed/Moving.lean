module
public import Resonant.BlockSpeed.Flat

@[expose] public noncomputable section
namespace Corner.BlockSpeed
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

theorem slope_speed (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ k)
    (hp : P ≤ p') (hp' : 9 ≤ p') (hε : 0 < ε) :
    ∀ᶠ i in R.l, ∀ t, |t| ≤ R.h i ^ p' → R.h i ^ p'/2 ≤ |t| →
      ‖slope (A₁ i) t - scalar k (2*ν₀.a*t)‖ ≤ ε*|t| := by
  obtain ⟨_,_,_,M,_,C⟩ := D.control
  filter_upwards [speed C G hc hp hp' (half_pos hε),flat C (p'+1),R.scale,
    R.zero.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))] with i hi hh hs he t ht hl
  have hb := (hh t (ht.trans (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hp))).2
  rw [Real.rpow_add_one hs.1.ne'] at hb
  refine (norm_sub_le_norm_sub_add_norm_sub _ (M i t) _).trans ?_
  have hj := mul_le_mul_of_nonneg_left he.le (Real.rpow_nonneg hs.1.le p')
  linarith [hi t ht hl,mul_le_mul_of_nonneg_left hl hε.le]

theorem slope_positive (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ k)
    (hp : P ≤ p') (hp' : 9 ≤ p') (K : ℝ) :
    ∀ᶠ i in R.l, ∀ t, |t| ≤ R.h i ^ p' → 0 ≤ t →
      ‖slope (A₁ i) t - scalar k (copyAt L₁ (R.h i) t (n₁ i) (m₁ i) false)‖ ≤ R.h i ^ K := by
  obtain ⟨_,_,_,M,_,C⟩ := D.control
  filter_upwards [common C G hc hp hp' (K+1),flat C (K+1),R.scale,
    R.zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i hi hh hs he t ht hl
  have hb := (hh t (ht.trans (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hp))).2
  refine ((norm_sub_le_norm_sub_add_norm_sub _ (M i t) _).trans (add_le_add hb (hi t ht hl))).trans ?_
  rw [Real.rpow_add_one hs.1.ne']
  linarith [mul_le_mul_of_nonneg_left he.le (Real.rpow_nonneg hs.1.le K)]

end Corner.BlockSpeed
