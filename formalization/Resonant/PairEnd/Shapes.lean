module
public import Resonant.PairEnd.Law
public import Resonant.Shapes.Choice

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

theorem shapes {f₀ : Revolution} (hr : PairRegime.Criterion)
    (hv : Calibrated ν₀) (hf : TorusFamily f₀) (ha : TorusAnalysis ν₀ f₀) :
    ShapeEnds ν₀ f₀ := by
  apply Shapes.ends_of_analysis ha
  intro ρ T hρ ht d g hd he hg
  obtain ⟨hm,hw,_,_,hs,hi,_⟩ := ht
  obtain ⟨b,hb,hU⟩ := TubeWeight.torus_data hd hv hf hρ hm he hg
  refine ⟨b,hb,fun U hu => ?_⟩
  let B : Base 3 := ⟨d,hd⟩
  let β : Weight B := ⟨b,hb.1,hb.2.1⟩
  have H : Source ν₀ (T.M ρ) (T.L ρ) (T.ψ ρ) β U
      (fun _ : Fin 1 => fun x φ => g (rev (T.M ρ) x φ)) :=
    ⟨hU _ hu,hw,fun _ => hs⟩
  exact law hr H hm.2.1 hi

end Corner.PairEnd
