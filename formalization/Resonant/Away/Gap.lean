module
public import Resonant.Reduce.Polynomial
public import Resonant.Reduce.Real
public import Resonant.Folds.Eigen

@[expose] public noncomputable section
namespace Corner.Away
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}

open Physical Nonlinear Folds Reduce
variable {B : Base N} {u v w p : X B} {φ ψ : Field N} {a : ℝ}


def Gap (d : Data N) (h : ℝ) (φ : Field N) (a : ℝ) :=
  ∀ e, Level d h φ e → a < |e|

lemma Gap.part (hg : Gap B.d h φ a) (A : Resolution B h φ) :
    Nonempty (Part A (Icc (-a) a) 0) := by
  have he : A.val ⁻¹' Icc (-a) a = ∅ := eq_empty_iff_forall_notMem.mpr
    fun j hj => (hg _ ⟨_, A.mode j⟩).not_ge (abs_le.mpr hj)
  have ht := Reduce.part A (Icc (-a) a) bddAbove_Icc
  rw [he,ncard_empty] at ht
  exact ht

lemma nonlinear_zero (ha : 0 < a) : nonlinear ha (0 : X B) = 0 := by
  rw [nonlinear_eq ha (by rw [norm_zero]; positivity),zero_pow (by decide : 2 ≠ 0)]

lemma Gap.fixed (hg : Gap B.d h φ a) (hh : 0 < h) (ha : 0 < a)
    (hφ : ClassicalField B.d φ) (hu : Realizes B φ u) (p : X B) :
    ∃ w : X B, Acts h u w (-(p + nonlinear ha w)) ∧
      a * ‖emb B w‖ ≤ 2 * ‖emb B p‖ := by
  obtain ⟨A⟩ := resolution B hh hφ
  obtain ⟨T⟩ := hg.part A
  let w := T.branch p 0 ha
  have hb := T.branch_acts ha p 0
  have hz (v : X B) : T.get v = 0 := Subsingleton.elim ..
  rw [map_zero,T.rest_apply,hz,map_zero,sub_zero,zero_sub] at hb
  have he : u = A.base := ContinuousMap.ext fun x => (hu x).symm
  rw [he]
  refine ⟨w,hb,?_⟩
  have hl := emb_bound (nonlinear_bound ha w 0)
  rw [nonlinear_zero,sub_zero,sub_zero] at hl
  have heq : w = -T.inv ha (p + nonlinear ha w) := by
    simpa only [map_zero,zero_sub] using T.branch_eq ha p 0
  have hi := T.sharp ha (p + nonlinear ha w)
  rw [← norm_neg,← map_neg,← heq,map_add] at hi
  linarith only [hl,hi.trans (norm_add_le ..)]

lemma Gap.injective (hg : Gap B.d h φ a) (hh : 0 < h) (ha : 0 < a)
    (hφ : ClassicalField B.d φ) (hu : Realizes B φ u) (hw : ‖w‖ < a/4) :
    ∀ v : X B, L (h^3) (u + h • w) v = 0 → v = 0 := by
  obtain ⟨A⟩ := resolution B hh hφ
  obtain ⟨T⟩ := hg.part A
  rw [show u = A.base from ContinuousMap.ext fun x => (hu x).symm]
  intro v hv
  have he : Acts h (A.base + h • w) v 0 := by simpa [Acts]
  have he' : Acts h A.base v (T.rest (-(twice w v))) := by
    rw [T.rest_apply,Subsingleton.elim (T.get _) 0,map_zero,sub_zero,twice_apply]
    simpa only [zero_sub] using he.unshift
  have hv' := T.unique ha (Subsingleton.elim _ _) he'
  rw [map_neg] at hv'
  exact T.linear_zero ha hw (eq_neg_iff_add_eq_zero.mp hv')

lemma regular {z : X B} (hh : 0 < h) (hz : Realizes B ψ z)
    (hi : ∀ v : X B, L (h^3) z v = 0 → v = 0) :
    Corner.Regular B.d h ψ := by
  rintro ⟨φ,hφ⟩
  obtain ⟨v,hv,he,_⟩ := kernel_of_zero hh hz (g := 0) (φ := φ) (by simpa [Data.perturb])
  rw [hi v he,map_zero] at hv
  simp at hv

end Corner.Away
