module
public import Resonant.MovingJet.Potential

@[expose] public noncomputable section
namespace Corner.MovingJet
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

structure Slice (Φ : E k → ℝ) (F Q : E k → E k) (a t r ε : ℝ) : Prop where
  nonzero : t ≠ 0
  potential : Potential Φ F r
  base : ‖F 0‖ ≤ ε * |t| * Real.sqrt |t|
  derivative : Linearized F Q a t r ε

theorem plane (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ k)
    (h : Origin R A₁ (fun _ => radial b)) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ ε > (0:ℝ), ∀ᶠ i in R.l, ∀ t, Ends (R.h i) p t →
      Slice (EndCriteria.energy B U β (R.h i) t (A₁ i).chart) ((A₁ i).chart.G t)
        (radial b) (2*ν₀.a*t) t (R.h i ^ T) ε := by
  filter_upwards [planar D G hc h,eventually_ge_atTop L] with T hh hl
  filter_upwards [hh,eventually_ge_atTop P] with p hp hp' ε hε
  filter_upwards [hp ε hε,potential D,R.scale,small_origin D hp' hε] with i hi hs he hu t ht
  have hv := hs t (ht.1.trans (Real.rpow_le_rpow_of_exponent_ge he.1 he.2 hp'))
  exact ⟨ht.nonzero he.1,hv.mono (Real.rpow_le_rpow_of_exponent_ge he.1 he.2 hl),
    hu t ht,hi t ht⟩

end Corner.MovingJet
