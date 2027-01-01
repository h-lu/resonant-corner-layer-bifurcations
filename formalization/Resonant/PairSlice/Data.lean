module
public import Resonant.PairSlice.Dilation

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

open DilateField

lemma scaled {Φ : E 4 → ℝ} {F : E 4 → E 4}
    (h : MovingJet.Slice Φ F (PairCubic.field D₃ B₃ B₄) (DilateField.sign a t * |t|) t r ε) :
    DilateField.Data (pull (Real.sqrt |t|) Φ) (actual (Real.sqrt |t|) F) (stretch (Real.sqrt |t|) F)
      (base (PairCubic.field D₃ B₃ B₄) (DilateField.sign a t)) (r / Real.sqrt |t|) ε := by
  have hs := Real.sqrt_pos.mpr (abs_pos.mpr h.nonzero)
  have hf := PairCubic.regular D₃ B₃ B₄
  refine DilateField.scaled hs h.potential (approximation hs h.potential.field hf
    (PairCubic.zero ..) (scale_deriv hf (PairCubic.homogeneous _ _ _) hs) ?_ ?_)
  · rw [pow_succ,Real.sq_sqrt (abs_nonneg _),← mul_assoc]
    exact h.base
  · rw [Real.sq_sqrt (abs_nonneg _)]
    exact h.derivative

lemma radius (hh : 0 < H) (hi : H < 1) (hl : 2*(T'+d+1) ≤ P) (ht : Ends H P t) :
    H^(-d) < H^T' / Real.sqrt |t| := by
  have hs := Real.sqrt_pos.mpr (abs_pos.mpr (ht.nonzero hh))
  have h₁ : Real.sqrt |t| ≤ H^(T'+d+1) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,ht.1.trans ?_⟩
    rw [← Real.rpow_mul_natCast hh.le]
    exact Real.rpow_le_rpow_of_exponent_ge hh hi.le (by push_cast; linarith)
  rw [lt_div_iff₀ hs]
  refine (mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hh.le _)).trans_lt ?_
  rw [← Real.rpow_add hh,show -d+(T'+d+1)=T'+1 by ring,Real.rpow_add_one hh.ne']
  exact mul_lt_of_lt_one_right (by positivity) hi

lemma origin (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁) (K : ℝ) (hp : P ≤ d) :
    ∀ᶠ i in R.l, ∀ t, Ends (R.h i) d t →
      ‖(A₁ i).chart.G t 0‖ ≤ R.h i ^ K * |t| * Real.sqrt |t| := by
  filter_upwards [BlockSpeed.zero D (K+((d+d)+1)),R.scale,
    R.zero.eventually (Iic_mem_nhds (show (0:ℝ) < 1/4 by positivity))] with i hi hs he t ht
  refine (hi t (ht.1.trans (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hp))).trans ?_
  rw [Real.rpow_add hs.1,Real.rpow_add_one hs.1.ne',Real.rpow_add hs.1,mul_assoc]
  have h₁ : |t| ≤ 1 := ht.1.trans (Real.rpow_le_one hs.1.le hs.2 (D.time.le.trans hp))
  have h₂ : |t| ≤ Real.sqrt |t| := Real.le_sqrt_of_sq_le (by nlinarith [abs_nonneg t])
  have h₃ : R.h i ^ d ≤ 2*|t| := by linarith [ht.2]
  rw [mul_assoc _ |t|,← mul_assoc (R.h i ^ d)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hs.1.le _)
  have := hs.1
  refine (mul_le_mul (mul_le_mul h₃ (h₃.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))) (by positivity) (by positivity))
    he (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Corner.PairSlice
