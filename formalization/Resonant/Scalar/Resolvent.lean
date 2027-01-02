module
public import Resonant.Scalar.Model
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public noncomputable section
namespace Corner.ScalarModel
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
open Corner.Germ Quadratic
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]


abbrev Spec (A : Type) [NormedCommRing A] [NormedAlgebra ℝ A] := Arg A × ℝ

def mult (w : Spec A) : A :=
  (κ w.1.1 * w.2) • (1:A) - (2:ℝ) • W w.1

def lin (w : Spec A) : A →L[ℝ] A :=
  ContinuousLinearMap.id ℝ A - δ w.1.1 ^ 3 •
    (op w.1.1).comp (ContinuousLinearMap.mul ℝ A (mult w))

def D (w : Spec A) := (lin w).inverse (vec w.1.1)
def R (w : Spec A) := op w.1.1 (mult w * D w)

def rhs (w : Spec A) :=
  w.1.1.2 + 2*w.1.2 + 2 * test w.1.1
    (Z w.1 * D w + w.1.2 • (vec w.1.1 * R w))

lemma mult_reg : ContDiffAt ℝ ω (mult (A := A)) 0 :=
  ((contDiffAt_fst.fst.fst.fst.fst.snd.mul contDiffAt_snd).smul
    (contDiffAt_const (c := (1:A)))).sub
    ((contDiffAt_const (c := (2:ℝ))).smul ((W_reg (A := A)).comp (f := Prod.fst) (0:Spec A) contDiffAt_fst))

lemma lin_reg : ContDiffAt ℝ ω (lin (A := A)) 0 := by
  have hm : ContDiffAt ℝ ω (fun w : Spec A => ContinuousLinearMap.mul ℝ A (mult w)) 0 :=
    (ContinuousLinearMap.mul ℝ A).contDiff.contDiffAt.comp 0 mult_reg
  exact contDiffAt_const.sub ((contDiffAt_fst.fst.fst.fst.fst.fst.pow 3).smul
    (contDiffAt_fst.fst.fst.fst.snd.fst.fst.clm_comp hm))

lemma lin_zero : lin (0:Spec A) = ContinuousLinearMap.id ℝ A := by
  apply ContinuousLinearMap.ext
  intro y
  simp [lin,δ]

lemma invertible_zero : (lin (0:Spec A)).IsInvertible := by
  rw [lin_zero]
  exact ⟨ContinuousLinearEquiv.refl ℝ A,rfl⟩

lemma invertible : ∀ᶠ w in 𝓝 (0:Spec A), (lin w).IsInvertible :=
  lin_reg.continuousAt.eventually invertible_zero.eventually_nhds

lemma D_reg : ContDiffAt ℝ ω (D (A := A)) 0 :=
  (invertible_zero.contDiffAt_map_inverse.comp 0 lin_reg).clm_apply
    contDiffAt_fst.fst.fst.fst.snd.fst.snd

lemma R_reg : ContDiffAt ℝ ω (R (A := A)) 0 :=
  contDiffAt_fst.fst.fst.fst.snd.fst.fst.clm_apply (mult_reg.mul D_reg)

lemma rhs_reg : ContDiffAt ℝ ω (rhs (A := A)) 0 :=
  (contDiffAt_fst.fst.snd.add (contDiffAt_const.mul contDiffAt_fst.snd)).add
    (contDiffAt_const.mul (contDiffAt_fst.fst.fst.fst.snd.snd.clm_apply
      (((Z_reg.comp (f := Prod.fst) _ contDiffAt_fst).mul D_reg).add
        (contDiffAt_fst.snd.smul (contDiffAt_fst.fst.fst.fst.snd.fst.snd.mul R_reg)))))

variable {w : Spec A}

lemma D_split (h : (lin w).IsInvertible) :
    D w = vec w.1.1 + δ w.1.1^3 • R w := by
  have he : vec w.1.1 = lin w (D w) := h.inverse_apply_eq.mp rfl
  exact (sub_eq_iff_eq_add.mp he.symm)

lemma R_eq (w : Spec A) :
    R w = op w.1.1 ((κ w.1.1 * w.2) • D w - (2:ℝ) • (W w.1 * D w)) := by
  rw [R,mult,sub_mul,smul_mul_assoc,smul_mul_assoc,one_mul]

end Corner.ScalarModel
