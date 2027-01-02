module
public import Resonant.Cluster.Bounds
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
variable {ι : Type} {R : Regime ι} {H Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
abbrev Levels (k : ℕ) := Fin k → ℝ

/-- At a fixed center only, we can use a diagonal basis. -/
structure Center (β : Weight B) (h : ℝ) (u : X B) (T : Frame B k)
    (D : MatrixR k) (l : Levels k) (a : ℝ) : Prop where
  gap : Gap β h u T D 0 a
  each : ∀ j, Gap β h u T D (l j) a
  diag : ∀ j, D (axis j) = l j • axis j

lemma Band.center (M : Band A I k) (ha : 0 < a)
    (hg : ∀ i, A.val i ∉ I → a ≤ |A.val i| ∧ ∀ μ ∈ I, a ≤ |A.val i - μ|) :
    Center β h A.base M.put M.block (fun j => A.val (M.ix j)) a := by
  exact ⟨M.spans.gap M.invariant ha (by simpa only [sub_zero] using
    (fun i hi => (hg i hi).1 : ∀ i, A.val i ∉ I → a ≤ |A.val i|)),
    fun j => M.spans.gap M.invariant ha (fun i hi => (hg i hi).2 _ (M.mem j)),M.block_axis⟩

lemma Center.mode {l : Levels k} (H : Center β h u T D l a) (j : Fin k) :
    β.mass (T (axis j)) (T (axis j)) = 1 ∧
      Acts h u (T (axis j)) (β.density * (l j • T (axis j))) := by
  refine ⟨?_,?_⟩
  · rw [H.gap.ortho.inner,inner_axis]; simp [axis]
  · rw [← map_smul,← H.diag]
    exact H.gap.inv _

variable {l : ι → Levels k}
structure Centers (β : Weight B) (R : Regime ι) (H : ι → ℝ) (V : ι → X B)
    (F : ι → Frame B k) (M : ι → MatrixR k) (l : ι → Levels k) (δ : ι → ℝ) : Prop where
  sep : ∀ᶠ i in R.l, Center β (H i) (V i) (F i) (M i) (l i) (δ i)
  scale : Scale R H V
  level : ∀ j, Cost R false (fun i => l i j)
  loss : Cost R false (fun i => (δ i)⁻¹)

namespace Centers
variable (C : Centers β R H V F M l δ)
include C

lemma frame : Cost R false F := by
  apply column_cost
  intro j
  exact C.scale.mode (β := β) (C.level j) (C.sep.mono fun _ hi => ⟨hi.gap.pos,hi.mode j⟩)

lemma block : Cost R false M := by
  apply column_cost
  intro j
  exact ((Cost.const R (axis j)).smul (C.level j)).congr (C.sep.mono fun _ hi => hi.diag j)

lemma regular : Regular β R H V F M (fun _ => 0) δ :=
  ⟨C.sep.mono fun _ hi => hi.gap,C.scale,C.frame,C.block,Cost.const R 0,C.loss⟩

lemma each (j : Fin k) : Regular β R H V F M (fun i => l i j) δ :=
  ⟨C.sep.mono fun _ hi => hi.each j,C.scale,C.frame,C.block,C.level j,C.loss⟩
end Centers


end Corner.Cluster
