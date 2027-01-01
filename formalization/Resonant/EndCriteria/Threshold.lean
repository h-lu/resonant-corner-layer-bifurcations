module
public import Resonant.EndCriteria.Lift

@[expose] public noncomputable section
namespace Corner.EndCriteria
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

def Phases (R : Regime ι) (β : Weight B) (U : Family N) (A : ι → ChartData B k)
    (tor : Bool) (B₁ B₂ : ι → ℝ) :=
  ∀ᶠ T : ℝ in atTop, TinyRoots R T A ∧
    ∀ᶠ p : ℝ in atTop, ∀ᶠ i in R.l, ∀ t, |t| ≤ R.h i ^ p → R.h i ^ p / 2 ≤ |t| →
      Reduced (energy B U β (R.h i) t (A i).chart) ((A i).chart.G t)
        tor t (R.h i ^ T) (B₁ i) (B₂ i)

def Along (R : Regime ι) (β : Weight B) (U : Family N) (k : ℕ)
    (tor : Bool) (B₁ B₂ : ι → ℝ) :=
  ∃ r > 0, ∀ M θ, Orders M θ → r < m₀ M θ →
    ∀ᶠ A : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∃ T > 0, ∃ C₀ > 0, ∀ᶠ i in R.l,
      EndWindow B.d U β.field tor k A M θ (R.h i) p T C₀ (B₁ i) (B₂ i)

theorem along (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ k)
    (D : EndGraph.Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
    (hP : Phases R β U A₁ tor B₁ B₂) : Along R β U k tor B₁ B₂ := by
  obtain ⟨T,hT,⟨hr,he⟩,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hP.and (LayerMatch.complete G hc D))).exists
  obtain ⟨C₀,hC,hn⟩ := ((eventually_gt_atTop (0:ℝ)).and (hh hr)).exists
  refine ⟨T+C₀,add_pos hT hC,fun M θ ho hm => ?_⟩
  filter_upwards [hn M θ ho hm] with A ha
  filter_upwards [ha,he] with p hp hx
  refine ⟨T,hT,C₀,hC,?_⟩
  filter_upwards [hp,hx] with i hi ht
  obtain ⟨off,h⟩ := hi
  exact LayerMatch.finish h (fun t ht' hl => atEnd h.1 ht' (ht t ht' hl))

def Ready (R : Regime ι) (v : Normal) (Y : Cylinder) (β : Weight B)
    (U : Family N) (P₃ : Feet N 1) (k : ℕ) (tor : Bool) (B₁ B₂ : ι → ℝ) :=
  ∀ {L P} {A : ι → ChartData B k} {e}, EndGraph.Graph R v Y β U P₃ L P A e →
    Phases R β U A tor B₁ B₂

lemma realize (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ k)
    (hf : Ready R ν₀ Y₀ β U P₃ k tor B₁ B₂) : Along R β U k tor B₁ B₂ := by
  obtain ⟨_,_,_,_,D⟩ := EndGraph.exists_graph G hc
  exact along G hc D (hf D)

end Corner.EndCriteria
