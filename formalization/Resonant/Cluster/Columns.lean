module
public import Resonant.Cluster.Center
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
variable {l : Levels k} {Y Z : Frame B k} {C M : MatrixR k}
abbrev Solver (B : Base N) (k : ℕ) := Frame B k →L[ℝ] Frame B k

def columns (β : Weight B) (h : ℝ) (u : X B) (T : Frame B k) (D : MatrixR k)
    (l : Levels k) : Solver B k :=
  ∑ j, (ContinuousLinearMap.smulRightL ℝ (E k) (X B) (EuclideanSpace.proj j)).comp
    ((green β h u T D (l j)).comp (ContinuousLinearMap.apply ℝ (X B) (axis j)))

lemma columns_axis (β : Weight B) (h : ℝ) (u : X B) (T : Frame B k) (D : MatrixR k)
    (l : Levels k) (Z : Frame B k) (j : Fin k) :
    columns β h u T D l Z (axis j) = green β h u T D (l j) (Z (axis j)) := by
  rw [columns,sum_apply,sum_apply]
  simp [axis]

lemma acts_columns (T Z : Frame B k) (he : ∀ j, Acts h u (T (axis j))
    (β.density * Z (axis j))) :
    ∀ ξ, Acts h u (T ξ) (β.density * Z ξ) := by
  intro ξ
  rw [cols T ξ,cols Z ξ,Finset.mul_sum]
  apply Acts.sum
  intro j _
  rw [mul_smul_comm]
  exact (he j).smul _

lemma Center.orth (H : Center β h u T D l a) (Z : Frame B k) (ξ : E k) :
    get β k T (columns β h u T D l Z ξ) = 0 := by
  rw [cols _ ξ,map_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [columns_axis,map_smul,(H.each j).orth,smul_zero]

lemma Center.solves (H : Center β h u T D l a) (Z : Frame B k) (ξ : E k) :
    Acts h u (columns β h u T D l Z ξ)
      (β.density * (rest β T (Z ξ) + columns β h u T D l Z (D ξ))) := by
  apply acts_columns (columns β h u T D l Z) ((rest β T).comp Z +
    (columns β h u T D l Z).comp D) _ ξ
  intro j
  rw [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    H.diag,map_smul,columns_axis]
  exact (H.each j).solves _


end Corner.Cluster
