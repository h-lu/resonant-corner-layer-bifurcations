module
public import Resonant.PairJet.Coefficients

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

theorem model (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ 4)
    (ht : Y₀.toroidal = true) (hi : Interaction ν₀ Y₀ L₁ ψ) :
    ∃ D₄ B₁ B₂, ∃ c₀ > 0, Coeff R ν₀ Y₀ ψ n₁ m₁ B₁ B₂ c₀ ∧
      Model R ν₀ Y₀ e₁ D₄ B₁ B₂ := by
  obtain ⟨D₄,hD⟩ := axes D G hc
  obtain ⟨B₅,B₆,c₀,hc₀,hm,hq⟩ := CenterBlocks.torus_limit G.hv G.model ht G.waves (G.sep ht) hi
  let B₁ i := B₅ (R.h i) (n₁ i) (m₁ i)
  let B₂ i := B₆ (R.h i) (n₁ i) (m₁ i)
  refine ⟨D₄,B₁,B₂,c₀,hc₀,?_,fun n hn j => ?_⟩
  · filter_upwards [R.down.eventually hm,positive hc] with i he hp
    exact he _ _ hp
  obtain ⟨a,ha,hq'⟩ := hq ((j+1:ℕ):ℝ) (by positivity)
  filter_upwards [R.pos,hc,R.down.eventually hq',D.align.basis,hD,positive hc,
    R.down.eventually (CubicDecay.absorb a (show (j:ℝ) < ↑(j+1:ℕ) by simp)),
    R.down.eventually (MeanWindow.centered G.hv G.model G.waves j),
    R.down.eventually (selected G.hv G.model G.waves G.sep)]
    with i hp h₁ h₂ h₃ h₄ h₅ h₆ hu hs x hx J hJ
  obtain ⟨α,β,hα,hβ,hγ⟩ := h₄ x
  obtain ⟨hz,he⟩ := h₂ _ _ h₅ h₃ x J hJ α β hα
  have h₇ := CenterBlocks.quadratic (hs _ _ h₁.1) h₃ (hu _ _ h₁.1).2 x
  refine bounds hn hx (by positivity) hJ h₇ hz ?_
  rw [PairCubic.energy_eq hβ hγ]
  rw [Real.rpow_natCast] at h₆ he
  exact he.trans (mul_le_mul_of_nonneg_right h₆ (by positivity))

end Corner.PairJet
