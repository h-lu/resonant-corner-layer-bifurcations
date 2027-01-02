module
public import Resonant.PairJet.Model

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

def field (D₄ : ι → PairAxes.Two) (B₁ B₂ : ι → ℝ) (i : ι) :=
  PairCubic.field (D₄ i) (B₁ i) (B₂ i)

def Flat (R : Regime ι) (A₁ : ι → ChartData B 4) (V₀ : ι → E 4 → E 4) :=
  ∀ n ≤ 3, Cost R true (fun i => iteratedFDeriv ℝ n ((A₁ i).chart.G 0 - V₀ i) 0)

lemma flat (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (G : Source ν₀ Y₀ L₁ ψ β U P₃)
    (hm : Model R ν₀ Y₀ e₁ D₄ B₁ B₂) :
    Flat R A₁ (field D₄ B₁ B₂) := by
  intro n hn K
  obtain ⟨j,hj⟩ := exists_nat_gt K
  filter_upwards [D.static.1.present,D.energy G j,R.pos,hm n hn j,
    R.down.eventually (CubicDecay.absorb (8192 * (n+1).factorial) hj)] with i hi he hp ho h'
  rw [Real.rpow_natCast] at he
  have hb := from_model hi hn (by positivity) (s := R.h i ^ j) (by positivity) he.1 ho
  refine hb.trans (le_trans ?_ h')
  exact le_of_eq (by ring)

lemma lower (hc : 0 < c₀) (h : Coeff R ν₀ Y₀ ψ n₁ m₁ B₁ B₂ c₀) (D₄ : ι → PairAxes.Two) :
    SpatialJet.Lower R (field D₄ B₁ B₂) 8 (c₀/8) := by
  filter_upwards [R.scale,h] with i hi hs x
  have := hi.1
  have hb := (mul_le_of_le_one_right hc.le (pow_le_one₀ hi.1.le hi.2 (n := 8))).trans hs.2.1
  have he := PairCubic.lower (D₄ i) (by positivity) hb hs.2.2.1 x
  norm_cast
  refine le_trans ?_ he
  exact le_of_eq (by ring)

end Corner.PairJet
