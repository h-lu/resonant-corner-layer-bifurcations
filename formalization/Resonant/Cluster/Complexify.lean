module
public import Resonant.Cluster.RealForm
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter Topology
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [NormedSpace ℝ Z] [IsScalarTower ℝ ℂ Z]
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
namespace RealForm
variable (P : RealForm V Y) (Q : RealForm W Z)

lemma re_extend (A : V →L[ℝ] W) (y : Y) :
    Q.re (P.extend Q A y) = A (P.re y) := P.real_part Q A y
lemma im_extend (A : V →L[ℝ] W) (y : Y) :
    Q.im (P.extend Q A y) = A (P.im y) := P.imag_part Q A y

lemma extend_up (A : V →L[ℝ] W) (v : V) :
    P.extend Q A (P.up v) = Q.up (A v) := by
  apply Q.ext
  · rw [P.re_extend,P.real,Q.real]
  · rw [P.im_extend,P.imag,Q.imag,map_zero]

def extendL : (V →L[ℝ] W) →L[ℝ] (Y →L[ℂ] Z) where
  toFun A := P.extend Q A
  map_add' A A' := by
    apply ContinuousLinearMap.ext
    intro y
    apply Q.ext
    · rw [P.re_extend,add_apply,add_apply,map_add,P.re_extend,P.re_extend]
    · rw [P.im_extend,add_apply,add_apply,map_add,P.im_extend,P.im_extend]
  map_smul' r A := by
    apply ContinuousLinearMap.ext
    intro y
    change P.extend Q (r • A) y = r • P.extend Q A y
    apply Q.ext
    · rw [P.re_extend,smul_apply,map_smul,P.re_extend]
    · rw [P.im_extend,smul_apply,map_smul,P.im_extend]
  cont := by
    apply (ContinuousLinearMap.restrictScalarsIsometry ℂ Y Z ℝ ℝ).isometry.isEmbedding.continuous_iff.mpr
    change Continuous (fun A => P.components Q A)
    unfold components
    fun_prop

end RealForm

end Corner.Cluster
