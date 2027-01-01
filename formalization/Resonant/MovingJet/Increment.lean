module
public import Resonant.BlockSpeed.Moving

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

def change (W : ℝ → E k → E k) (t : ℝ) (x : E k) :=
  (fderiv ℝ (W t) x - fderiv ℝ (W t) 0) -
    (fderiv ℝ (W 0) x - fderiv ℝ (W 0) 0)

lemma mixed (hs : SpatialJet.Smooth W₁ r s) (hv : Vary W₁ r s 2 a)
    (ht : |t| ≤ s) (hx : ‖ξ‖ ≤ r) :
    ‖change W₁ t ξ‖ ≤ a*|t| * ‖ξ‖ := by
  have h₀ : |(0:ℝ)| ≤ s := by rw [abs_zero]; exact (abs_nonneg _).trans ht
  have hf (x : E k) (hx : x ∈ closedBall 0 r) :
      ContDiffAt ℝ ∞ (fderiv ℝ (W₁ t) - fderiv ℝ (W₁ 0)) x := by
    rw [mem_closedBall,dist_zero_right] at hx
    exact ((hs.slice ht hx).fderiv_right (m := ∞) (by simp)).sub
      ((hs.slice h₀ hx).fderiv_right (m := ∞) (by simp))
  have hb : ∀ x : E k, x ∈ closedBall 0 r →
      ‖fderiv ℝ (fderiv ℝ (W₁ t) - fderiv ℝ (W₁ 0)) x‖ ≤ a*|t| := by
    intro x hx'
    rw [mem_closedBall,dist_zero_right] at hx'
    have hh := hv t ht x hx' 0 h₀ x hx'
    rw [sub_zero,sub_self,norm_zero,max_eq_left (abs_nonneg _)] at hh
    have ha := hs.slice ht hx'
    have hd := hs.slice h₀ hx'
    have he : fderiv ℝ (W₁ t) - fderiv ℝ (W₁ 0) =ᶠ[𝓝 x] fderiv ℝ (W₁ t - W₁ 0) := by
      filter_upwards [(ha.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp),
        (hd.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with y hy hy'
      rw [Pi.sub_apply,fderiv_sub (hy.differentiableAt one_ne_zero) (hy'.differentiableAt one_ne_zero)]
    rw [he.fderiv_eq,← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv,
      iteratedFDeriv_sub_apply (ha.of_le (by simp)) (hd.of_le (by simp))]
    exact hh
  have h := (convex_closedBall (0:E k) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => (hf z hz).differentiableAt (by simp)) hb
    (mem_closedBall_self ((norm_nonneg _).trans hx))
    (show ξ ∈ closedBall 0 r by simpa)
  rw [sub_zero,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm] at h
  exact h

end Corner.MovingJet
