module
public import Resonant.Cluster.UniformBounds
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
variable {mode : Bool} {S₀ : ι → Set ℝ} {T₀ : ι → ℝ → Frame B k} {D₀ : ι → ℝ → MatrixR k}
variable {P₀ : ι → ℝ → System B k} {ζ : ι → ComplexAmp k} {ξ₀ : ι → E k} {σ : ι → ℝ}
variable {L₀ P Q₀ : ℝ} {e₀ : ι → ℝ → Fin k → Field N} {Z₀ : ι → ℝ → ComplexAmp k → E N → ℂ}
    {Y₀ : ι → ChartData B k}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {θ : ι → Y} {v₀ : ι → E N}
    {f₀ : ι → Y → X B} {g₀ : ι → Y × E N → ℝ}
    {A₀ : ChartData B k} {ζ₀ : ComplexAmp k} {b₀ : ℝ}
variable (C : Controlled β U c R τ S₀ mode δ T₀ D₀ d L L₀ Y₀)
include C

lemma Controlled.bounds (n : ℕ) :
    ∀ᶠ a : ℝ in atTop, ∀ᶠ i in R.l,
      ComplexBound B.d (Y₀ i).graphC n (τ i) (R.h i ^ L) (a * R.h i ^ (-a)) ∧
      ∀ ξ, ‖ξ‖ ≤ R.h i ^ L → ChartBound B.d (Y₀ i).chart n (τ i) ξ (a * R.h i ^ (-a)) := by
  let X₁ := fun i => {ξ : E k | ‖ξ‖ ≤ R.h i ^ L}
  let X₂ := fun i => {ζ : ComplexAmp k | ‖ζ‖ < 2 * R.h i ^ L}
  have hr : ∀ᶠ i in (RankOne.across R X₁).l, ‖i.2‖ ≤ R.h i.1 ^ L :=
    RankOne.over_iff.mpr (Eventually.of_forall fun _ _ hx => hx)
  have hc : ∀ᶠ i in (RankOne.across R X₂).l, ‖i.2‖ ≤ 2 * R.h i.1 ^ L :=
    RankOne.over_iff.mpr (Eventually.of_forall fun _ _ hx => (show _ < _ from hx).le)
  filter_upwards [(C.across X₁).real_bounds hr n,(C.across X₂).complex_bounds hc n] with a h₁ h₂
  exact (RankOne.over_iff.mp h₂).and (RankOne.over_iff.mp h₁)

omit C

def SliceOK (B : Base N) (U : Family N) (b : Field N) (c : Line) (h : ℝ)
    (S : Set ℝ) (mode : Bool) (L L₀ P : ℝ) (A : ChartData B k) :=
  ∀ t, |t| ≤ h ^ P →
    ClusterSlice B.d U b c h (tick mode h t) t L L₀ S A.chart ∧
    ComplexSlice B.d U b c (tick mode h t) t (h ^ L) A.chart A.graphC

def BoundOK (B : Base N) (h L P : ℝ) (A : ChartData B k) (n : ℕ) (a : ℝ) :=
  ∀ t, |t| ≤ h ^ P →
    ComplexBound B.d A.graphC n t (h ^ L) (a * h ^ (-a)) ∧
    ∀ ξ, ‖ξ‖ ≤ h ^ L → ChartBound B.d A.chart n t ξ (a * h ^ (-a))

def FlatOK (B : Base N) (h P : ℝ) (A : ChartData B k) (n : ℕ) (K : ℝ) :=
  ∀ t, |t| ≤ h ^ P → ChartFlat B.d A.chart n t (h ^ K)

def UniformGraphs (β : Weight B) (U : Family N) (c : Line) (R : Regime ι)
    (S : ι → Set ℝ) (mode : Bool) (k : ℕ) (L L₀ P : ℝ) :=
  ∃ A : ι → ChartData B k,
    (∀ᶠ i in R.l, SliceOK B U β.field c (R.h i) (S i) mode L L₀ P (A i)) ∧
    (∀ n, ∀ᶠ a : ℝ in atTop, ∀ᶠ i in R.l, BoundOK B (R.h i) L P (A i) n a) ∧
    ∀ n K, ∀ᶠ i in R.l, FlatOK B (R.h i) P (A i) n K

lemma Constructed.uniform (h : Constructed β U c R S₀ mode k L L₀ P) :
    UniformGraphs β U c R S₀ mode k L L₀ P := by
  obtain ⟨_,_,_,_,A,C⟩ := h
  exact ⟨A,boxes_iff.mp C.slices,fun n => (C.bounds n).mono fun _ ha => boxes_iff.mp ha,
    fun n K => boxes_iff.mp (C.flat_chart n K)⟩

lemma Windows.uniform (h : Windows β U R S₀ mode k) (E : Setting β U c) :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ L₀ : ℝ in atTop, ∀ᶠ P : ℝ in atTop,
      UniformGraphs β U c R S₀ mode k L L₀ P :=
  (h.constructed E).mono fun _ hx => hx.mono fun _ hy => hy.mono fun _ hz => hz.uniform


end Corner.Cluster
