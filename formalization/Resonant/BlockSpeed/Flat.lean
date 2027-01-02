module
public import Resonant.BlockSpeed.Output

@[expose] public noncomputable section
namespace Corner.BlockSpeed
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

def slope (A : ChartData B k) (t : ℝ) := fderiv ℝ (A.chart.G t) 0

lemma errors (C : Controlled β U c R τ S₀ true δ F₁ M₁ d L L₀ A₁) :
    Cost R true (fun i => (A₁ i).chart.G (τ i) 0) ∧
    Cost R true (fun i => slope (A₁ i) (τ i) - M₁ i (τ i)) := by
  have h := local_aux C
  have hr : Cost R false (fun i => ((A₁ i).sys (τ i)).reader) := by
    simp_rw [C.traced.sys]
    exact (C.driven.paths.reader 0).val
  constructor
  · have hz := bounds h (Cost.const R (0:E k))
    have hh := (hz.source (n := 0) (by decide)).flat
    apply (apply_right hr hh).congr
    exact hz.path.mono fun _ hi => value hi
  apply RankOne.operator_cost
  intro f hf
  have hz := bounds h hf
  have hh := (hz.source (n := 1) (by decide)).flat
  apply (apply_right hr hh).congr
  filter_upwards [hz.path] with i hi
  have he : M₁ i (τ i) = ((A₁ i).sys (τ i)).block := by rw [C.traced.sys]; rfl
  rw [he]
  exact differential hi

lemma flat (C : EndGraph.Control R β U L L₀ P δ F₁ M₁ d A₁) (K : ℝ) :
    ∀ᶠ i in R.l, ∀ t, |t| ≤ R.h i ^ P →
      ‖(A₁ i).chart.G t 0‖ ≤ R.h i ^ K ∧ ‖slope (A₁ i) t - M₁ i t‖ ≤ R.h i ^ K :=
  boxes_iff.mp (((errors C).1 K).and ((errors C).2 K))

lemma zero (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁) (K : ℝ) :
    ∀ᶠ i in R.l, ∀ t, |t| ≤ R.h i ^ P → ‖(A₁ i).chart.G t 0‖ ≤ R.h i ^ K := by
  obtain ⟨_,_,_,_,_,C⟩ := D.control
  exact (flat C K).mono fun _ hi t ht => (hi t ht).1

end Corner.BlockSpeed
