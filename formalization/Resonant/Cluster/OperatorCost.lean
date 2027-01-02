module
public import Resonant.Cluster.Model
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
section
variable {E₁ E₂ E₃ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]

lemma comp_cost {f : ι → E₂ →L[ℝ] E₃} {g : ι → E₁ →L[ℝ] E₂}
    (hf : Cost R false f) (hg : Cost R flat g) :
    Cost R flat (fun i => (f i).comp (g i)) :=
  RankOne.operator_cost fun _ hx => by
    simp only [ContinuousLinearMap.comp_apply]
    exact apply_right hf (apply_left hg hx)

lemma cost_fst {f : ι → E₁ × E₂} (hf : Cost R flat f) :
    Cost R flat (fun i => (f i).1) := hf.clm (ContinuousLinearMap.fst ℝ E₁ E₂)

lemma cost_snd {f : ι → E₁ × E₂} (hf : Cost R flat f) :
    Cost R flat (fun i => (f i).2) := hf.clm (ContinuousLinearMap.snd ℝ E₁ E₂)

lemma bil_cost (L : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {x : ι → E₁} {y : ι → E₂}
    (hx : Cost R false x) (hy : Cost R flat y) :
    Cost R flat (fun i => L (x i) (y i)) := by
  have h₁ := hx.clm (Z := E₂ →L[ℝ] E₃) L
  exact apply_right h₁ hy
end

/-- Name the inherited operator-space instances so nested applications
do not repeatedly search through all the scalar actions on the function space. -/
scoped instance frameGroup : NormedAddCommGroup (Frame B k) := inferInstance
scoped instance frameSpace : NormedSpace ℝ (Frame B k) := inferInstance
scoped instance frameComplete : CompleteSpace (Frame B k) := inferInstance
scoped instance matrixGroup : NormedAddCommGroup (MatrixR k) := inferInstance
scoped instance matrixSpace : NormedSpace ℝ (MatrixR k) := inferInstance
lemma completeEnd (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] :
    CompleteSpace (Y →L[ℝ] Y) := inferInstance
scoped instance matrixComplete : CompleteSpace (MatrixR k) := completeEnd (E k)

variable {l : ι → Levels k}

lemma Centers.columns_cost (C : Centers β R H V F M l δ) :
    Cost R false (fun i => columns β (H i) (V i) (F i) (M i) (l i)) := by
  apply RankOne.operator_cost
  intro Y hy
  apply column_cost
  intro j
  simp only [columns_axis]
  exact (C.each j).act (apply_right hy (Cost.const R (axis j)))

lemma Centers.correct_cost (C : Centers β R H V F M l δ) :
    Cost R false (fun i => correct β (H i) (V i) (F i) (M i) (l i)) := by
  apply RankOne.operator_cost
  intro X hx
  have ha := cost_fst hx
  have hb := cost_snd hx
  have h₁ := (comp_cost C.frame ha).sub (apply_right C.columns_cost hb)
  have h₂ := ((comp_cost C.block ha).sub (comp_cost ha C.block)).add
    (comp_cost (get_cost β C.frame) hb)
  exact h₁.prod h₂


end Corner.Cluster
