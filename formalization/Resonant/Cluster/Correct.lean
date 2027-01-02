module
public import Resonant.Cluster.Columns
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
abbrev Step (B : Base N) (k : ℕ) := Frame B k × MatrixR k
abbrev Feed (B : Base N) (k : ℕ) := MatrixR k × Frame B k
abbrev Correction (B : Base N) (k : ℕ) := Feed B k →L[ℝ] Step B k

def correct (β : Weight B) (h : ℝ) (u : X B) (T : Frame B k) (D : MatrixR k)
    (l : Levels k) : Correction B k :=
  let L := ContinuousLinearMap.compL ℝ (E k) (E k) (E k)
  let P := ContinuousLinearMap.fst ℝ (MatrixR k) (Frame B k)
  let Q := ContinuousLinearMap.snd ℝ (MatrixR k) (Frame B k)
  (((ContinuousLinearMap.compL ℝ (E k) (E k) (X B) T).comp P) -
    (columns β h u T D l).comp Q).prod
    (((L D - L.flip D).comp P) +
      (ContinuousLinearMap.compL ℝ (E k) (X B) (E k) (get β k T)).comp Q)

lemma correct_eq (β : Weight B) (h : ℝ) (u : X B) (T : Frame B k) (D : MatrixR k)
    (l : Levels k) (C : MatrixR k) (Z : Frame B k) :
    correct β h u T D l (C,Z) =
      (T.comp C - columns β h u T D l Z,D.comp C - C.comp D + (get β k T).comp Z) := rfl

lemma Center.correct_get (H : Center β h u T D l a)
    (he : (Y,M) = correct β h u T D l (C,Z)) (ξ : E k) :
    get β k T (Y ξ) = C ξ := by
  rw [correct_eq,Prod.mk.injEq] at he
  rw [he.1,sub_apply,map_sub,ContinuousLinearMap.comp_apply,H.gap.ortho,H.orth,sub_zero]

lemma Center.correct_acts (H : Center β h u T D l a)
    (he : (Y,M) = correct β h u T D l (C,Z)) (ξ : E k) :
    Acts h u (Y ξ) (β.density * (Y (D ξ) + T (M ξ) - Z ξ)) := by
  rw [correct_eq,Prod.mk.injEq] at he
  rw [he.1,he.2,sub_apply,ContinuousLinearMap.comp_apply]
  convert (H.gap.inv (C ξ)).sub (H.solves Z ξ) using 1
  rw [← mul_sub]
  congr 1
  simp only [sub_apply,add_apply,ContinuousLinearMap.comp_apply,map_add,map_sub,rest_apply]
  abel


end Corner.Cluster
