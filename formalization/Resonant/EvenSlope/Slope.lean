module
public import Resonant.EvenSlope.Reflection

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

lemma restricted (h : ContDiffAt ℝ ∞ (Function.uncurry W₁) (t,0)) :
    fderiv ℝ (W₁ t) 0 = (fderiv ℝ (Function.uncurry W₁) (t,0)).comp (SpatialJet.insert k) := by
  have he := (h.differentiableAt (by simp)).hasFDerivAt.comp (0:E k)
    ((hasFDerivAt_const (𝕜 := ℝ) t (0:E k)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0:E k)))
  exact he.fderiv

lemma slope_pair
    (hs : ∀ x ∈ closedBall (0:ℝ × E k) r, ContDiffAt ℝ ∞ (Function.uncurry W₁) x)
    (hb : ∀ x ∈ closedBall (0:ℝ × E k) r,
      ‖iteratedFDeriv ℝ 3 (Function.uncurry W₁) x‖ ≤ a)
    (ha : 0 ≤ a) (ht : |t| ≤ r) :
    ‖(fderiv ℝ (W₁ t) 0 + fderiv ℝ (W₁ (-t)) 0) -
      (fderiv ℝ (W₁ 0) 0 + fderiv ℝ (W₁ 0) 0)‖ ≤ a * (r+r) * |t| := by
  have hu (t : ℝ) : ‖(t,(0:E k))‖ = |t| := by simp [Prod.norm_def]
  have he := reflection (Q₂ := fderiv ℝ (Function.uncurry W₁))
    (fun x hx => (hs x hx).fderiv_right (by simp))
    (fun x hx => by rw [norm_iteratedFDeriv_fderiv]; exact hb x hx) ha
    (show ‖(t,(0:E k))‖ ≤ r by rwa [hu])
  have hm (b : ℝ) (h : |b| ≤ r) :=
    restricted (hs (b,0) (by rw [mem_closedBall,dist_zero_right,hu]; exact h))
  rw [hm t ht,hm (-t) (by rwa [abs_neg]),hm 0 (by rw [abs_zero]; exact (abs_nonneg _).trans ht),
    ← ContinuousLinearMap.add_comp,← ContinuousLinearMap.add_comp,← ContinuousLinearMap.sub_comp]
  rw [hu,show -(t,(0:E k)) = (-t,0) by simp] at he
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ (E k))).trans he)

end Corner.EvenSlope
