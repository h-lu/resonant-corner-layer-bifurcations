module
public import Resonant.EvenSlope.Scalar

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

lemma relative (hH : 0 < H) (h : H ≤ 1/8) (ht : Ends H p' t) (K : ℝ) :
    H ^ (p'+(K+1)) ≤ H ^ (K+1)*|t| * 2 ∧
      H ^ (K+1)*|t| * 2*4 ≤ H ^ K * |t| := by
  rw [Real.rpow_add hH,Real.rpow_add_one hH.ne']
  constructor
  · linarith [mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ H^K * H by positivity)]
  · linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ H ^ K * |t| by positivity)]

theorem common (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ k) (K : ℝ) :
    ∀ᶠ p : ℝ in atTop, ∀ᶠ i in R.l, ∀ t, Ends (R.h i) p t →
      ∃ s, ‖slope (A₁ i) t - scalar k s‖ ≤ R.h i ^ K * |t| := by
  filter_upwards [even D (K+1),eventually_ge_atTop P,eventually_ge_atTop (9:ℝ)]
    with p he hp hp'
  filter_upwards [he,zero D G hc (p+(K+1)),BlockSpeed.slope_positive D G hc hp hp' (p+(K+1)),
    R.pos,R.zero.eventually (Iic_mem_nhds (show (0:ℝ) < 1/8 by norm_num))]
    with i hi hz hs hh hu t ht
  obtain ⟨h₁,h₂⟩ := relative hh hu ht K
  rcases le_total 0 t with hg|hg
  · exact ⟨_,(hs t ht.1 hg).trans (by linarith [Real.rpow_pos_of_pos hh (p+(K+1))])⟩
  · have hf := reflected (hz.trans h₁) ((hi _ ht.1).trans (le_mul_of_one_le_right
      (by positivity) (by norm_num : (1:ℝ) ≤ 2)))
      ((hs (-t) (by rw [abs_neg]; exact ht.1) (neg_nonneg.mpr hg)).trans h₁)
    exact ⟨_,hf.trans (by linarith)⟩

lemma normalize (ht : t ≠ 0) (hc : |s - 2*a*t| ≤ a*|t|) :
    ∃ b : ℝ, a ≤ b ∧ b ≤ 3*a ∧ s = DilateField.sign b t * |t| := by
  refine ⟨s/t,?_,?_,?_⟩
  · rcases lt_or_gt_of_ne ht with h|h
    · rw [le_div_iff_of_neg h]
      rw [abs_of_neg h,abs_le] at hc
      linarith
    rw [le_div_iff₀ h]
    rw [abs_of_pos h,abs_le] at hc
    linarith
  · rcases lt_or_gt_of_ne ht with h|h
    · rw [div_le_iff_of_neg h]
      rw [abs_of_neg h,abs_le] at hc
      linarith
    rw [div_le_iff₀ h]
    rw [abs_of_pos h,abs_le] at hc
    linarith
  · rw [DilateField.sign_time,div_mul_cancel₀ s ht]

end Corner.EvenSlope
