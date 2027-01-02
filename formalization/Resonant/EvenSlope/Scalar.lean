module
public import Resonant.EvenSlope.Bound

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

lemma reflected {A C D : MatrixR k} (h₀ : ‖A‖ ≤ r)
    (he : ‖C + D - (A + A)‖ ≤ r)
    (hp : ‖D - scalar k s‖ ≤ r) :
    ‖C - scalar k (-s)‖ ≤ 4*r := by
  have h : C - scalar k (-s) = ((C + D - (A+A)) + (A+A)) - (D - scalar k s) := by
    rw [show scalar k (-s) = -scalar k s by rw [scalar,neg_smul,scalar]]
    abel
  rw [h]
  apply (norm_sub_le _ _).trans
  have hg := (norm_add_le (C + D - (A+A)) (A+A)).trans
    (add_le_add he ((norm_add_le _ _).trans (add_le_add h₀ h₀)))
  linarith

lemma zero (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ k) :
    Cost R true (fun i => slope (A₁ i) 0) := by
  let p := max P 9
  have h₁ : Cost R true (fun i => slope (A₁ i) 0 -
      scalar k (copyAt L₁ (R.h i) 0 (n₁ i) (m₁ i) false)) := by
    intro K
    filter_upwards [R.pos,BlockSpeed.slope_positive D G hc (le_max_left P 9)
      (le_max_right ..) K] with i hi he
    exact he 0 (by rw [abs_zero]; positivity) le_rfl
  have h₂ : Cost R true (fun i => scalar k (copyAt L₁ (R.h i) 0 (n₁ i) (m₁ i) false)) := by
    intro K
    obtain ⟨j,hj⟩ := exists_nat_gt K
    filter_upwards [hc,R.scale,R.down.eventually (MeanWindow.centered G.hv G.model G.waves j)]
      with i hi hs hh
    have hx := (hh _ _ hi.1).2 false
    have he := Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hj.le
    rw [Real.rpow_natCast] at he
    rw [scalar,norm_smul,Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_id_le ..)).trans ?_
    simpa [copyAt,timeH] using hx.trans he
  exact (h₁.add h₂).congr (Eventually.of_forall fun _ => (sub_add_cancel ..).symm)

lemma scalar_norm (s t : ℝ) : ‖scalar 4 s - scalar 4 t‖ = |s-t| := by
  rw [scalar,scalar,← sub_smul,norm_smul,ContinuousLinearMap.norm_id,Real.norm_eq_abs,mul_one]

end Corner.EvenSlope
