module
public import Resonant.Cluster.Frame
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
lemma real_smul_c (r : ℝ) (y : Y) : (r:ℂ) • y = r • y :=
  (IsScalarTower.algebraMap_smul ℂ r y)

def complexLinear (F : Y →L[ℝ] Z) (hi : ∀ y, F (Complex.I • y) = Complex.I • F y) :
    Y →L[ℂ] Z where
  toFun := F
  map_add' := map_add F
  map_smul' := by
    intro z y
    change F (z • y) = z • F y
    conv_lhs => rw [← Complex.re_add_im z]
    conv_rhs => rw [← Complex.re_add_im z]
    rw [add_smul,add_smul,mul_smul,mul_smul,map_add,real_smul_c,
      real_smul_c,real_smul_c,real_smul_c,map_smul,map_smul,hi]
  cont := F.continuous

structure RealForm (V Y : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] where
  re : Y →L[ℝ] V
  im : Y →L[ℝ] V
  up : V →L[ℝ] Y
  real : ∀ v, re (up v) = v
  imag : ∀ v, im (up v) = 0
  realI : ∀ y, re (Complex.I • y) = -im y
  imagI : ∀ y, im (Complex.I • y) = re y
  ext : ∀ {x y}, re x = re y → im x = im y → x = y

namespace RealForm
variable (P : RealForm V Y) (Q : RealForm W Z)

def components (A : V →L[ℝ] W) : Y →L[ℝ] Z :=
  Q.up.comp (A.comp P.re) + Complex.I • Q.up.comp (A.comp P.im)

omit [IsScalarTower ℝ ℂ Y] in
lemma real_part (A : V →L[ℝ] W) (y : Y) :
    Q.re (P.components Q A y) = A (P.re y) := by
  simp only [components,add_apply,smul_apply,ContinuousLinearMap.comp_apply,map_add,
    Q.realI,Q.real,Q.imag,neg_zero,add_zero]

omit [IsScalarTower ℝ ℂ Y] in
lemma imag_part (A : V →L[ℝ] W) (y : Y) :
    Q.im (P.components Q A y) = A (P.im y) := by
  simp only [components,add_apply,smul_apply,ContinuousLinearMap.comp_apply,map_add,
    Q.imagI,Q.real,Q.imag,zero_add]

omit [IsScalarTower ℝ ℂ Y] in
lemma commutes (A : V →L[ℝ] W) (y : Y) :
    P.components Q A (Complex.I • y) = Complex.I • P.components Q A y := by
  apply Q.ext
  · rw [real_part,Q.realI,imag_part,P.realI,map_neg]
  · rw [imag_part,Q.imagI,real_part,P.imagI]

def extend (A : V →L[ℝ] W) : Y →L[ℂ] Z := complexLinear (P.components Q A) (P.commutes Q A)
end RealForm


end Corner.Cluster
