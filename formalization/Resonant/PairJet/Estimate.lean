module
public import Resonant.PairCubic.Third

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

lemma from_model
    (H : JetEnergy.Present β U (density N) h I A₀) (hn : n ≤ 3)
    (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (he : EnergyError ν₀ B.d U (single Y₀) β.field h e₃ A₀.chart ε)
    (hm : ∀ x : E 4, ‖x‖ ≤ 1 → ∀ J, ModelCoefficients ν₀ (single Y₀) h e₃ x J →
      |J (n+1) - (if n = 3 then PairCubic.energy D₃ B₃ B₄ x else 0)| ≤ s) :
    ‖iteratedFDeriv ℝ n (A₀.chart.G 0 - PairCubic.field D₃ B₃ B₄) 0‖ ≤
      4096 * ((ε+s) * (n+1).factorial) := by
  have hd := PairCubic.smooth D₃ B₃ B₄
  rw [← PairCubic.gradient_eq,((RadialJet.on_chart H hd).iteratedFDeriv ℝ n).eq_of_nhds]
  refine RadialJet.estimate H.smooth hd.contDiffAt (by omega) (by positivity) fun x hx => ?_
  obtain ⟨J,hJ,hb⟩ := he x hx
  simp only [PairCubic.radial,show (n+1=4) ↔ (n=3) by simp]
  exact (abs_sub_le _ (J (n+1)) _).trans (add_le_add (hb _ (by omega)) (hm x hx J hJ))

lemma positive (hc : CentersAt R Y₀ L₁ n₁ m₁ 4) :
    ∀ᶠ i in R.l, CenterAt L₁ (R.h i) (n₁ i) (m₁ i) := by
  filter_upwards [hc] with i hi
  refine ⟨hi.1.2.1,Nat.pos_of_ne_zero ?_,hi.1.2.2⟩
  intro he
  have := hi.2
  simp [CenterRank.rank,he] at this

lemma axes (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ 4) :
    ∃ D₄ : ι → PairAxes.Two, ∀ᶠ i in R.l,
      PairAxes.Associated (D₄ i) (e₁ i) (m₁ i) (ψ (R.h i) (n₁ i) (m₁ i)) := by
  have hh : ∀ᶠ i in R.l, ∃ J : PairAxes.Two,
      PairAxes.Associated J (e₁ i) (m₁ i) (ψ (R.h i) (n₁ i) (m₁ i)) := by
    filter_upwards [R.down.eventually (selected G.hv G.model G.waves G.sep),
      D.align.basis,hc,positive hc] with i hs he hi hp
    exact PairAxes.axes (hs _ _ hi.1) hp.2.1 he
  exact select_eventually hh

end Corner.PairJet
