module
public import Resonant.PairScale.Read

@[expose] public noncomputable section
namespace Corner.PairScale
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

lemma spatial_bound (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁) (n : ℕ) :
    Cost R false (fun i => iteratedFDeriv ℝ n ((A₁ i).chart.G 0) 0) := by
  obtain ⟨a,ha,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and (D.bounds n)).exists
  refine Cost.of_le ((Rate.const R ha.le).prod (Rate.power R (-a))
    (R.pos.mono fun _ hi => Real.rpow_nonneg hi.le _)) ?_
  filter_upwards [hb,R.pos,chart D] with i hi hp hc
  have ht : |(0:ℝ)| ≤ R.h i ^ P := by rw [abs_zero]; exact Real.rpow_nonneg hp.le _
  have hx : ‖(0:E 4)‖ ≤ R.h i ^ L := by rw [norm_zero]; exact Real.rpow_nonneg hp.le _
  have he := ((hi 0 ht).2 0 hx).1
  rw [spatial (hc _ (SpatialJet.mem.mpr ⟨ht,hx⟩))]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans he)
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ (E 4))

lemma cost (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (h : PairJet.Flat R A₁ (PairJet.field D₄ B₁ B₂)) :
    Cost R false B₁ ∧ Cost R false B₂ := by
  have hc := (spatial_bound D 3).sub (h 3 le_rfl).bounded
  have hf : Cost R false (fun i => iteratedFDeriv ℝ 3 (PairJet.field D₄ B₁ B₂ i) 0) := by
    apply hc.congr
    filter_upwards [R.pos,chart D] with i hp hd
    have ht := hd.slice (t := 0) (ξ := 0) (by rw [abs_zero]; positivity)
      (by rw [norm_zero]; positivity)
    unfold PairJet.field
    rw [iteratedFDeriv_sub_apply (ht.of_le (by simp))
      ((PairCubic.regular _ _ _).contDiffAt.of_le (by simp)),sub_sub_cancel]
  have hh := (Rate.const R (show (0:ℝ) ≤ 2 by norm_num)).prod hf (Eventually.of_forall fun _ => norm_nonneg _)
  constructor
  · exact Cost.of_le hh (Eventually.of_forall fun i =>
      (Real.norm_eq_abs _).le.trans ((le_add_of_nonneg_right
        (abs_nonneg _)).trans (coefficients (D₄ i) (B₁ i) (B₂ i))))
  · exact Cost.of_le hh (Eventually.of_forall fun i =>
      (Real.norm_eq_abs _).le.trans ((le_add_of_nonneg_left
        (abs_nonneg _)).trans (coefficients (D₄ i) (B₁ i) (B₂ i))))

end Corner.PairScale
