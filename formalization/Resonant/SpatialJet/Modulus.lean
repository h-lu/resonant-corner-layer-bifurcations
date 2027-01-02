module
public import Resonant.SpatialJet.Box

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

lemma shrink (R : Regime ι) (hp : a+L < P) (hε : 0 < ε) :
    ∀ᶠ i in R.l, a * R.h i ^ (-a) * R.h i ^ P ≤ ε * R.h i ^ L := by
  have h := (R.rpow (show 0 < -a+P-L by linarith)).const_mul a
  rw [mul_zero] at h
  filter_upwards [h.eventually (Iic_mem_nhds hε),R.pos] with i hi hi'
  have he := mul_le_mul_of_nonneg_right (show a*R.h i ^ (-a+P-L) ≤ ε from hi)
    (show 0 ≤ R.h i ^ L by positivity)
  rwa [mul_assoc,← Real.rpow_add hi',sub_add_cancel,Real.rpow_add hi',← mul_assoc] at he

lemma temporal (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁) (n : ℕ)
    (K : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℝ in atTop, ∀ᶠ i in R.l, ∀ t, |t| ≤ R.h i ^ p → ∀ x, ‖x‖ ≤ R.h i ^ L →
      ‖iteratedFDeriv ℝ n ((A₁ i).chart.G t) x -
        iteratedFDeriv ℝ n ((A₁ i).chart.G 0) x‖ ≤ ε * R.h i ^ K := by
  obtain ⟨a,ha,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and (bound D n)).exists
  filter_upwards [eventually_ge_atTop P,eventually_gt_atTop (a+K)] with p hp hp'
  filter_upwards [R.scale,hb,shrink R hp' hε] with i hi hv hh t ht x hx
  have hj := ht.trans (Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hp)
  have he := hv t hj x hx 0 (by rw [abs_zero]; exact (abs_nonneg _).trans hj) x hx
  rw [sub_zero,sub_self,norm_zero,max_eq_left (abs_nonneg _)] at he
  exact he.trans ((mul_le_mul_of_nonneg_left ht
    (mul_nonneg ha.le (Real.rpow_nonneg hi.1.le _))).trans hh)

lemma space (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁) (n : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ ε > (0:ℝ), ∀ᶠ i in R.l, ∀ x, ‖x‖ ≤ R.h i ^ T →
      ‖iteratedFDeriv ℝ n ((A₁ i).chart.G 0) x -
        iteratedFDeriv ℝ n ((A₁ i).chart.G 0) 0‖ ≤ ε := by
  obtain ⟨a,ha,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and (bound D n)).exists
  filter_upwards [eventually_ge_atTop L,eventually_gt_atTop (a+0)] with T hT hT' ε hε
  filter_upwards [R.scale,hb,shrink R hT' hε] with i hi hv hh x hx
  have hj := hx.trans (Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hT)
  have ht : |(0:ℝ)| ≤ R.h i ^ P := by rw [abs_zero]; exact Real.rpow_nonneg hi.1.le _
  have he := hv 0 ht x hj 0 ht 0 (by rw [norm_zero]; exact (norm_nonneg _).trans hj)
  rw [sub_zero,sub_zero,abs_zero,max_eq_right (norm_nonneg _)] at he
  rw [Real.rpow_zero,mul_one] at hh
  exact he.trans ((mul_le_mul_of_nonneg_left hx
    (mul_nonneg ha.le (Real.rpow_nonneg hi.1.le _))).trans hh)

end Corner.SpatialJet
