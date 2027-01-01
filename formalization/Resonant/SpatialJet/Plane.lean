module
public import Resonant.SpatialJet.Tiny

@[expose] public noncomputable section
namespace Corner.SpatialJet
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
open RadialJet
variable {W₁ : ℝ → E k → E k} {z₁ z₂ : ℝ × E k} {d₁ d₂ : ℝ}
  {Y₁ Y₂ : Type} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
  [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] {f₅ : Y₁ → Y₂} {O : Set Y₁}
  {z₃ z₄ : Y₁}
variable {F₁ : ι → E k → E k}

lemma lower_radial (R : Regime ι) (hb : 0 < b) :
    Lower (k := k) R (fun _ => radial b) 0 b := by
  unfold Lower
  filter_upwards with i x
  rw [radial,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.rpow_zero]
  linarith [show 0 ≤ b*‖x‖^3 by positivity]

lemma tiny_radial (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (hb : 0 < b) (h : Origin R A₁ (fun _ => radial b)) :
    ∀ᶠ T : ℝ in atTop, TinyRoots R T A₁ := by
  filter_upwards [close D (fixed R (smooth_radial b)) h,eventually_ge_atTop L] with T hc hl
  apply tiny D _ (lower_radial R hb) hb hl
  simpa only [Small,Real.rpow_zero,mul_one] using hc b hb

theorem plane (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (G : Source ν₀ Y₀ L₁ ψ β U P₃)
    (hc : CentersAt R Y₀ L₁ n₁ (fun _ => 0) k)
    (ho : OnePair ν₀ Y₀ L₁ ψ) (h₃ : CubicDecay.Third ν₀ Y₀ L₁) :
    ∀ᶠ T : ℝ in atTop, TinyRoots R T A₁ := by
  obtain ⟨_,hb,h⟩ := RadialJet.plane D G hc ho h₃
  exact tiny_radial D hb h


lemma zero_degree (ht : Y₀.toroidal = false) :
    CentersAt (EndCriteria.centers Y₀ L₁) Y₀ L₁ EndCriteria.meridian (fun _ => 0) 2 := by
  filter_upwards [EndCriteria.center_plane (L₁ := L₁) ht] with i hi
  have he := hi.1.1.resolve_left (by simp [ht])
  rw [he] at hi
  exact hi

theorem complete (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (G : Source ν₀ Y₀ L₁ ψ β U P₃)
    (hc : CentersAt R Y₀ L₁ n₁ (fun _ => 0) k)
    (ho : OnePair ν₀ Y₀ L₁ ψ) (h₃ : CubicDecay.Third ν₀ Y₀ L₁) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ C₀ : ℝ in atTop,
      ∀ M θ, Orders M θ → T+C₀ < m₀ M θ → ∀ᶠ A : ℝ in atTop,
        ∀ᶠ p : ℝ in atTop, ∀ᶠ i in R.l, ∃ off,
          Complete B U β A M θ (R.h i) p T C₀ (A₁ i).chart off := by
  filter_upwards [LayerMatch.complete G hc D,plane D G hc ho h₃] with T hi hr
  exact hi hr


end Corner.SpatialJet
