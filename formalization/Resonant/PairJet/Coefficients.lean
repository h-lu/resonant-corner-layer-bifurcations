module
public import Resonant.CenterBlocks.TorusLimit
public import Resonant.PairJet.Estimate

@[expose] public noncomputable section
namespace Corner.PairJet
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

def Model (R : Regime ι) (ν₀ : Normal) (Y₀ : Cylinder) (e₁ : ι → Fin 4 → Packet 1)
    (D₄ : ι → PairAxes.Two) (B₁ B₂ : ι → ℝ) :=
  ∀ n ≤ 3, ∀ j : ℕ, ∀ᶠ i in R.l,
    ∀ x : E 4, ‖x‖ ≤ 1 → ∀ J, ModelCoefficients ν₀ (single Y₀) (R.h i) (e₁ i) x J →
      |J (n+1) - (if n = 3 then PairCubic.energy (D₄ i) (B₁ i) (B₂ i) x else 0)| ≤ R.h i ^ j

def Coeff (R : Regime ι) (ν₀ : Normal) (Y₀ : Cylinder) (ψ : Traveling) (n₁ m₁ : ι → ℕ)
    (B₁ B₂ : ι → ℝ) (c₀ : ℝ) :=
  ∀ᶠ i in R.l, CenterBlocks.InteractionAt ν₀ Y₀ ψ (R.h i) (n₁ i) (m₁ i)
    (B₁ i) (B₂ i) c₀

lemma bounds {A₃ : ℕ → ℝ} {x : E 4} (hj : m ≤ 3) (hx : ‖x‖ ≤ 1)
    (ha : 0 ≤ a) (hM : ModelCoefficients ν₀ (single Y₀) h e₃ x A₃)
    (hu : |packetForm ν₀ (single Y₀) h (packetSum e₃ x) (packetSum e₃ x)| ≤ a*‖x‖^2)
    (ht : A₃ 3 = 0) (hv : |2*A₃ 4 - 2*PairCubic.energy D₃ B₃ B₄ x| ≤ a*‖x‖^4) :
    |A₃ (m+1) - (if m = 3 then PairCubic.energy D₃ B₃ B₄ x else 0)| ≤ a := by
  interval_cases m
  · simpa [hM.2.1] using ha
  · simp only [Nat.reduceAdd,show (1:ℕ) ≠ 3 by decide,ite_false,sub_zero,hM.2.2.1,
      abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [mul_le_of_le_one_right ha (pow_le_one₀ (norm_nonneg _) hx (n := 2))]
  · simpa [ht] using ha
  · simp only [ite_true,Nat.reduceAdd]
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hv
    linarith [mul_le_of_le_one_right ha (pow_le_one₀ (norm_nonneg _) hx (n := 4))]

end Corner.PairJet
