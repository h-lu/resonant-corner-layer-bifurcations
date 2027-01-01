module
public import Resonant.Cluster.System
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
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
namespace System
variable {P : System B k}

lemma Good.real_eq (hg : P.Good r ζ) :
    (field B).re (P.wave r ζ) +
      P.inv (P.error + (field B).re (P.wave r ζ ^ 2)) = P.frame ((amp k).re ζ) := by
  have h := congrArg (field B).re (P.equation hg)
  rwa [map_add,kernel,RealForm.re_extend,map_add,RealForm.real,liftC,
    RealForm.re_extend] at h

lemma Good.imag_eq (hg : P.Good r ζ) :
    (field B).im (P.wave r ζ) + P.inv ((field B).im (P.wave r ζ ^ 2)) =
    P.frame ((amp k).im ζ) := by
  have h := congrArg (field B).im (P.equation hg)
  rwa [map_add,kernel,RealForm.im_extend,map_add,RealForm.imag,zero_add,liftC,
    RealForm.im_extend] at h

lemma re_output (P : System B k) (r : ℝ) (ζ : ComplexAmp k) :
    (amp k).re (P.GC r ζ) = P.block ((amp k).re ζ) +
      P.reader (P.error + (field B).re (P.wave r ζ ^ 2)) := by
  rw [GC,map_add,matrix,RealForm.re_extend,extract,RealForm.re_extend,map_add,RealForm.real]

lemma im_output (P : System B k) (r : ℝ) (ζ : ComplexAmp k) :
    (amp k).im (P.GC r ζ) = P.block ((amp k).im ζ) +
      P.reader ((field B).im (P.wave r ζ ^ 2)) := by
  rw [GC,map_add,matrix,RealForm.im_extend,extract,RealForm.im_extend,map_add,
    RealForm.imag,zero_add]

def RealAt (P : System B k) (r : ℝ) (ξ : E k) :=
  P.Good r (realAmp ξ) ∧ 2 * ‖P.inv‖ * ‖P.wave r (realAmp ξ)‖ < 1

lemma imag_zero (K : Op B) (w : XC B) (he : (field B).im w + K ((field B).im (w^2)) = 0)
    (hs : 2 * ‖K‖ * ‖w‖ < 1) : (field B).im w = 0 := by
  rw [im_sq,add_eq_zero_iff_eq_neg] at he
  by_contra hn
  have hb := congrArg norm he
  rw [norm_neg] at hb
  have hl := hb.le.trans (K.le_opNorm _)
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hl
  have ht := (norm_mul_le ((field B).re w) ((field B).im w)).trans
    (mul_le_mul_of_nonneg_right (norm_re w) (norm_nonneg _))
  have hh := hl.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht (by norm_num)) (norm_nonneg _))
  linarith only [hh,mul_lt_mul_of_pos_right hs (norm_pos_iff.mpr hn)]

lemma RealAt.wave (h : P.RealAt r ξ) : P.wave r (realAmp ξ) = (field B).up (P.wR r ξ) := by
  have he := h.1.imag_eq
  rw [← amp_up,(amp k).imag,map_zero,amp_up] at he
  exact real_value (imag_zero _ _ he h.2)

lemma RealAt.z_eq (h : P.RealAt r ξ) : P.zC r (realAmp ξ) = (field B).up (P.zR r ξ) := by
  rw [zC,P.zR_eq,h.wave,lift_real,map_sub]

lemma RealAt.matrix (h : P.RealAt r ξ) :
    P.GC r (realAmp ξ) = realAmp (P.GR r ξ) := by
  apply (amp k).ext
  · exact ((amp k).real (P.GR r ξ)).symm
  rw [im_output,h.wave,up_sq,RealForm.imag,map_zero,← amp_up,RealForm.imag,map_zero,
    ← amp_up,RealForm.imag,add_zero]
end System


namespace System
variable {P : System B k}

lemma RealAt.fixed (h : P.RealAt r ξ) :
    P.wR r ξ + P.inv (P.error + P.wR r ξ ^ 2) = P.frame ξ := by
  have he := h.1.real_eq
  rwa [h.wave,up_sq,RealForm.real,RealForm.real,← amp_up,RealForm.real] at he

lemma RealAt.output (h : P.RealAt r ξ) :
    P.GR r ξ = P.block ξ + P.reader (P.error + P.wR r ξ ^ 2) := by
  rw [GR,re_output,h.wave,up_sq,RealForm.real,← amp_up,RealForm.real]

lemma real_solves (P : System B k) (he : w + P.inv (P.error + w^2) = P.frame ξ) :
    (field B).up w + P.kernel ((field B).up w ^ 2) = P.drive (realAmp ξ) := by
  rw [drive_real,up_sq,kernel,RealForm.extend_up,← map_add]
  congr 1
  rw [eq_sub_iff_add_eq,← he,map_add P.inv]
  abel
end System

end Corner.Cluster
