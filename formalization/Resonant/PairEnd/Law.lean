module
public import Resonant.PairEnd.Inputs

@[expose] public noncomputable section
namespace Corner.PairEnd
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
open PairRegime

lemma ready (hr : PairRegime.Criterion)
    (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ 4)
    (h : PairScale.Uniform R ν₀ Y₀ ψ n₁ m₁ β U P₃ B₁ B₂ c₀) :
    EndCriteria.Ready R ν₀ Y₀ β U P₃ 4 true B₁ B₂ := by
  obtain ⟨d,hd,he⟩ := high hr (numbers h G.hv.a_pos)
  have hv := PairScale.valid h.pos h.coeff
  intro L P A e D
  obtain ⟨D₄,hD⟩ := h.jets D
  filter_upwards [PairJet.tiny D hD h.pos h.coeff,PairSlice.slices D G hc hD hd] with T ht hp
  refine ⟨ht,?_⟩
  filter_upwards [hp,eventually_ge_atTop (2*(T+d+1))] with p hh hl
  filter_upwards [he,hv,hh,R.pos,R.zero.eventually (gt_mem_nhds zero_lt_one)]
    with i hy hs h₀ hu hi t ht₁ ht₂
  obtain ⟨b,hb,hb',hj⟩ := h₀ t ⟨ht₁,ht₂⟩
  exact apply_slice hy hb hb' hs.2.1 hs.2.2.1 hs.2.2.2 G.hv.a_pos (Real.rpow_pos_of_pos hu _)
    (PairSlice.radius hu hi hl ⟨ht₁,ht₂⟩) hj

theorem law (hr : PairRegime.Criterion)
    (G : Source ν₀ Y₀ L₁ ψ β U P₃)
    (ht : Y₀.toroidal = true) (hi : Interaction ν₀ Y₀ L₁ ψ) :
    EndLaw ν₀ B.d U β.field Y₀ L₁ ψ := by
  have hc := EndCriteria.center_torus (L₁ := L₁) ht
  obtain ⟨_,_,_,h⟩ := PairScale.uniform G hc ht hi
  exact EndCriteria.torus G ht (PairScale.valid h.pos h.coeff) (ready hr G hc h)

end Corner.PairEnd
