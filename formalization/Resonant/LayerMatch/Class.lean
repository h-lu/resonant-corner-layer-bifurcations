module
public import Resonant.LayerMatch.Interior

@[expose] public noncomputable section
namespace Corner.LayerMatch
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

def Complete (B : Base N) (U : Family N) (β : Weight B) (A : ℝ) (M : ℕ)
    (θ H p T C₀ : ℝ) (C : ClusterChart N k) (off : ℕ) :=
  Included B U β A M θ H p T C₀ C off ∧
  ∀ t : ℝ, |t| ≤ H ^ p → ∀ x ∈ rootBall C t (H^T), ‖x‖ < H^T ∧
    let h := timeH H t
    let u := lift U h (C.w t x)
    Layer B.d B.d.surface A M θ h u ∧ InteriorBounds B.d A M θ h u

lemma interior (G : Source ν₀ Y₀ L₁ ψ β U P₃) (ho : Orders M' θ)
    (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁) (hr : TinyRoots R T' A₁) (J' : ℝ) :
    ∀ᶠ A : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ᶠ i in R.l, ∀ off,
      Included B U β A M' θ (R.h i) p T' J' (A₁ i).chart off →
      Complete B U β A M' θ (R.h i) p T' J' (A₁ i).chart off := by
  filter_upwards [strict G ho] with A hA
  filter_upwards [root_lift D hr (m₀ M' θ + 1),hr (T'+1),eventually_gt_atTop (0:ℝ)]
    with p hw hx hp
  have ht := boxes_small R hp
  filter_upwards [hw,hx,boxes_iff.mp (power ht (m₀ M' θ)),boxes_iff.mp
    ((Isolate.move ht).down.eventually hA),R.pos,R.zero.eventually (gt_mem_nhds zero_lt_one)]
    with i he hf hg ha hh hi off ho'
  refine ⟨ho',?_⟩
  intro t ht' x h
  have hp' : 0 < timeH (R.h i) t := by unfold timeH; positivity
  refine ⟨(hf t ht' _ h).trans_lt (Real.rpow_lt_rpow_of_exponent_gt hh hi (by linarith)),
    ha t ht' _ (solves ho' ht' h).1 (lift_bound hp' ?_)⟩
  exact fun y hy => (he t ht' x h y hy).trans (hg t ht')

theorem complete (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ k)
    (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁) :
    ∀ᶠ T : ℝ in atTop, TinyRoots R T A₁ → ∀ᶠ C₀ : ℝ in atTop,
      ∀ M θ, Orders M θ → T+C₀ < m₀ M θ → ∀ᶠ A : ℝ in atTop,
        ∀ᶠ p : ℝ in atTop, ∀ᶠ i in R.l, ∃ off,
          Complete B U β A M θ (R.h i) p T C₀ (A₁ i).chart off := by
  filter_upwards [included G hc D] with T hT hr
  filter_upwards [hT] with C₀ h₀ M θ ho hm
  filter_upwards [interior G ho D hr C₀] with A ha
  filter_upwards [ha,h₀ M θ ho hm A] with p hp hi
  filter_upwards [hp,hi] with i hh he
  obtain ⟨off,hh'⟩ := he
  exact ⟨off,hh off hh'⟩

lemma finish {off : ℕ} {tor : Bool}
    (H₀ : Complete B U β A' M' θ H P T' J' C off)
    (he : ∀ t, |t| ≤ H ^ P → H ^ P / 2 ≤ |t| →
      AtEnd B.d U β.field C tor off (timeH H t) t (H^T') a b) :
    EndWindow B.d U β.field tor k A' M' θ H P T' J' a b := by
  refine ⟨C,off,fun t ht => ?_⟩
  obtain ⟨hs,hc,hh⟩ := H₀.1 t ht
  exact ⟨hs,hc,hh,H₀.2 t ht,he t ht⟩

end Corner.LayerMatch
