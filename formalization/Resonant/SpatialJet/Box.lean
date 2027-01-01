module
public import Resonant.SpatialJet.Slice

@[expose] public noncomputable section
namespace Corner.SpatialJet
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
open RadialJet
variable {W₁ : ℝ → E k → E k} {z₁ z₂ : ℝ × E k} {d₁ d₂ : ℝ}
  {Y₁ Y₂ : Type} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
  [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] {f₅ : Y₁ → Y₂} {O : Set Y₁}
  {z₃ z₄ : Y₁}

def domain (k : ℕ) (r s : ℝ) := closedBall (0:ℝ) s ×ˢ closedBall (0:E k) r

lemma mem : (t,ξ) ∈ domain k r s ↔ |t| ≤ s ∧ ‖ξ‖ ≤ r := by
  simp [domain,Real.norm_eq_abs]

def Smooth (W : ℝ → E k → E k) (r s : ℝ) :=
  ∀ z ∈ domain k r s, ContDiffAt ℝ ∞ (Function.uncurry W) z

lemma chart (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁) :
    ∀ᶠ i in R.l, Smooth (A₁ i).chart.G (R.h i ^ L) (R.h i ^ P) := by
  obtain ⟨_,h⟩ := D.original
  filter_upwards [h] with i hi z hz
  obtain ⟨t,x⟩ := z
  obtain ⟨ht,hx⟩ := mem.mp hz
  obtain ⟨_,_,he⟩ := (hi t ht).1.2.2.2
  exact (he x hx).1.2.2.2.2.2.1

lemma Smooth.slice (h : Smooth W₁ r s) (ht : |t| ≤ s) (hx : ‖ξ‖ ≤ r) :
    ContDiffAt ℝ ∞ (W₁ t) ξ := by
  exact (h _ (mem.mpr ⟨ht,hx⟩)).comp ξ (contDiffAt_const.prodMk contDiffAt_id)

def Vary (W : ℝ → E k → E k) (r s : ℝ) (n : ℕ) (M : ℝ) :=
  ∀ t : ℝ, |t| ≤ s → ∀ x : E k, ‖x‖ ≤ r →
    ∀ t' : ℝ, |t'| ≤ s → ∀ y : E k, ‖y‖ ≤ r →
      ‖iteratedFDeriv ℝ n (W t) x - iteratedFDeriv ℝ n (W t') y‖ ≤
        M * max |t-t'| ‖x-y‖

lemma bound (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁) (n : ℕ) :
    ∀ᶠ a : ℝ in atTop, ∀ᶠ i in R.l,
      Vary (A₁ i).chart.G (R.h i ^ L) (R.h i ^ P) n (a * R.h i ^ (-a)) := by
  filter_upwards [D.bounds (n+1)] with a ha
  filter_upwards [chart D,ha] with i hi hb t ht x hx t' ht' y hy
  have h₁ := mem.mpr ⟨ht,hx⟩
  have h₂ := mem.mpr ⟨ht',hy⟩
  refine (difference (hi _ h₁) (hi _ h₂) n).trans ?_
  have hc : Convex ℝ (domain k (R.h i ^ L) (R.h i ^ P)) :=
    (convex_closedBall _ _).prod (convex_closedBall _ _)
  have h := jets (n := n) (a := a * R.h i ^ (-a)) hc hi (fun z hz =>
    ((hb z.1 (mem.mp hz).1).2 z.2 (mem.mp hz).2).1) h₂ h₁
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] using h

end Corner.SpatialJet
