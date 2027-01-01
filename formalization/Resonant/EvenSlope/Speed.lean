module
public import Resonant.EvenSlope.Common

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

theorem speed {A : ι → ChartData B 4} {e : ι → Fin 4 → Packet 1}
    (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A e)
    (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ 4)
    (hK : 0 < d) :
    ∀ᶠ p : ℝ in atTop, ∀ᶠ i in R.l, ∀ t, Ends (R.h i) p t →
      ∃ b : ℝ, ν₀.a ≤ b ∧ b ≤ 3*ν₀.a ∧
        ‖slope (A i) t - scalar 4 (DilateField.sign b t * |t|)‖ ≤ R.h i ^ d * |t| := by
  filter_upwards [common D G hc d,eventually_ge_atTop P,eventually_ge_atTop (9:ℝ)]
    with p he hp hp'
  have ha := half_pos G.hv.a_pos
  filter_upwards [he,BlockSpeed.slope_speed D G hc hp hp' ha,
    (R.rpow hK).eventually (Iic_mem_nhds ha),R.pos]
    with i hi hs hh hu t ht
  obtain ⟨s,h⟩ := hi t ht
  have hm : |s - 2*ν₀.a*t| ≤ ν₀.a * |t| := by
    rw [← scalar_norm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (slope (A i) t) _).trans ?_
    rw [norm_sub_rev]
    have hj := h.trans (mul_le_mul_of_nonneg_right hh (abs_nonneg t))
    linarith [hs t ht.1 ht.2]
  obtain ⟨b,hb,hb',rfl⟩ := normalize (ht.nonzero hu) hm
  exact ⟨b,hb,hb',h⟩

end Corner.EvenSlope
