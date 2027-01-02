module
public import Resonant.EvenSlope.Slope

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
    {Q₂ : Z₂ → E k} {x₂ : Z₂}

lemma even (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁) (K : ℝ) :
    ∀ᶠ p : ℝ in atTop, ∀ᶠ i in R.l, ∀ t, |t| ≤ R.h i ^ p →
      ‖(slope (A₁ i) t + slope (A₁ i) (-t)) -
        (slope (A₁ i) 0 + slope (A₁ i) 0)‖ ≤ R.h i ^ K * |t| := by
  obtain ⟨a,ha,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and (D.bounds 3)).exists
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop P,eventually_gt_atTop (a+K)]
    with p hp hP hK
  filter_upwards [R.scale,SpatialJet.chart D,hb,shrink R hK (show (0:ℝ) < 1/2 by norm_num)]
    with i hs hd hi hh t ht
  have hm (z : ℝ × E k) (hz : z ∈ closedBall 0 (R.h i ^ p)) :
      z ∈ domain k (R.h i ^ L) (R.h i ^ P) := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hz
    exact SpatialJet.mem.mpr ⟨hz.1.trans (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hP),
      hz.2.trans (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hp)⟩
  have := hs.1
  refine (slope_pair (fun z hz => hd z (hm z hz)) (a := a * R.h i ^ (-a))
    (fun z hz => ?_) (by positivity) ht).trans
    (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have hu := SpatialJet.mem.mp (hm z hz)
  exact ((hi _ hu.1).2 _ hu.2).1

end Corner.EvenSlope
