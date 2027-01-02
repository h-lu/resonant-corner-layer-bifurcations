module
public import Resonant.PairScale.Cost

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

lemma valid (hc : 0 < c₀) (he : PairJet.Coeff R ν₀ Y₀ ψ n₁ m₁ B₁ B₂ c₀) :
    EndCriteria.Valid R ν₀ Y₀ ψ n₁ m₁ B₁ B₂ := by
  filter_upwards [he,R.pos] with i hi hp
  exact ⟨hi.1,hc.trans_le hi.2.1,abs_pos.mp (lt_of_lt_of_le (by positivity) hi.2.2.1),
    abs_pos.mp (lt_of_lt_of_le (by positivity) hi.2.2.2)⟩

lemma unique (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ 4)
    (ht : Y₀.toroidal = true) {B₅ B₆ : ι → ℝ} {c₁ : ℝ}
    (he : PairJet.Coeff R ν₀ Y₀ ψ n₁ m₁ B₁ B₂ c₀) (he' : PairJet.Coeff R ν₀ Y₀ ψ n₁ m₁ B₅ B₆ c₁) :
    ∀ᶠ i in R.l, B₁ i = B₅ i ∧ B₂ i = B₆ i := by
  filter_upwards [he,he',PairJet.positive hc,
    R.down.eventually (Quartic.centers G.hv G.model ht G.waves (G.sep ht))]
    with i h h' hp hi
  obtain ⟨ha,hf⟩ := hi _ _ hp
  obtain ⟨_,_,_,hu⟩ := ha.coefficients hf
  obtain ⟨h₁,h₂⟩ := hu _ _ h.1
  obtain ⟨h₃,h₄⟩ := hu _ _ h'.1
  exact ⟨h₁.trans h₃.symm,h₂.trans h₄.symm⟩

structure Uniform (R : Regime ι) (ν₀ : Normal) (Y₀ : Cylinder)
    (ψ : Traveling) (n₁ m₁ : ι → ℕ) (β : Weight B) (U : Family N) (P₃ : Feet N 1)
    (B₁ B₂ : ι → ℝ) (c₀ : ℝ) : Prop where
  pos : 0 < c₀
  coeff : PairJet.Coeff R ν₀ Y₀ ψ n₁ m₁ B₁ B₂ c₀
  first : Cost R false B₁
  second : Cost R false B₂
  jets : ∀ {L P : ℝ} {A₁ : ι → ChartData B 4} {e₁ : ι → Fin 4 → Packet 1},
    EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁ →
      ∃ D₄, PairJet.Flat R A₁ (PairJet.field D₄ B₁ B₂)

theorem uniform (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ 4)
    (ht : Y₀.toroidal = true) (hi : Interaction ν₀ Y₀ L₁ ψ) :
    ∃ B₁ B₂ c₀, Uniform R ν₀ Y₀ ψ n₁ m₁ β U P₃ B₁ B₂ c₀ := by
  obtain ⟨_,_,_,_,D⟩ := EndGraph.exists_graph G hc
  obtain ⟨D₄,B₁,B₂,c₀,hc₀,he,hm⟩ := model D G hc ht hi
  obtain ⟨h₁,h₂⟩ := cost D (PairJet.flat D G hm)
  refine ⟨B₁,B₂,c₀,hc₀,he,h₁,h₂,fun {L P A₁ e₁} D' => ?_⟩
  obtain ⟨D₅,B₅,B₆,c₁,_,he',hm'⟩ := model D' G hc ht hi
  refine ⟨D₅,PairJet.flat D' G ?_⟩
  intro n hn j
  filter_upwards [unique G hc ht he he',hm' n hn j] with i hu hj
  rw [hu.1,hu.2]
  exact hj

end Corner.PairScale
