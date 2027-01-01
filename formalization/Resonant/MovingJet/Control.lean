module
public import Resonant.MovingJet.Increment

@[expose] public noncomputable section
namespace Corner.MovingJet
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

lemma mixed_bound (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁) (K : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ ε > (0:ℝ), ∀ᶠ i in R.l,
      ∀ t, |t| ≤ R.h i ^ P → ∀ x, ‖x‖ ≤ R.h i ^ T →
        ‖change (A₁ i).chart.G t x‖ ≤ ε * R.h i ^ K * |t| := by
  obtain ⟨a,ha,h⟩ := ((eventually_gt_atTop (0:ℝ)).and (SpatialJet.bound D 2)).exists
  filter_upwards [eventually_gt_atTop (a+K),eventually_ge_atTop L] with T ht hl ε hε
  filter_upwards [SpatialJet.chart D,h,R.scale,SpatialJet.shrink R ht hε] with i hs hv hi he t hp x hx
  have hp' := hx.trans (Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hl)
  refine (mixed hs hv hp hp').trans ?_
  rw [mul_right_comm]
  have hh := hi.1
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hx (by positivity)).trans he) (abs_nonneg _)

lemma shift {J₁ J₂ J₃ J₄ J₅ : MatrixR k} :
    ‖J₁ - (J₂+J₃)‖ ≤
       ‖J₁-J₄-J₅‖ + ‖J₄-J₂‖ + ‖J₅-J₃‖ := by
  have hh : J₁ - (J₂+J₃) = J₁-J₄-J₅+(J₄-J₂)+(J₅-J₃) := by abel
  rw [hh]
  exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le ..) _)

lemma combine (hs : SpatialJet.Smooth W₁ r s) (hf : ContDiff ℝ ∞ F)
    (hz : fderiv ℝ F 0 = 0) (h₀ : 0 ≤ s) (hx : ‖ξ‖ ≤ r)
    (hc : SpatialJet.Close (W₁ 0 - F) r a b) (D : MatrixR k) :
    ‖fderiv ℝ (W₁ t) ξ - (D + fderiv ℝ F ξ)‖ ≤
      ‖change W₁ t ξ‖ + ‖fderiv ℝ (W₁ t) 0 - D‖ + (4*a + b*‖ξ‖^2) := by
  have hξ := (hc _ hx).2.1
  have hr := (norm_nonneg _).trans hx
  have hq : |(0:ℝ)| ≤ s := by simpa
  have he := (hc 0 (by simpa)).2.1
  rw [fderiv_sub ((hs.slice hq hx).differentiableAt (by simp))
    (hf.differentiable (by simp) ξ)] at hξ
  rw [fderiv_sub ((hs.slice hq (by simpa using hr)).differentiableAt (by simp))
    (hf.differentiable (by simp) 0),hz,sub_zero,norm_zero] at he
  refine (shift (J₄ := fderiv ℝ (W₁ t) 0)
    (J₅ := fderiv ℝ (W₁ 0) ξ - fderiv ℝ (W₁ 0) 0)).trans ?_
  rw [sub_right_comm (fderiv ℝ (W₁ 0) ξ)]
  refine add_le_add le_rfl ((norm_sub_le ..).trans ?_)
  linarith

end Corner.MovingJet
