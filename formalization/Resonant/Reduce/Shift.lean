module
public import Resonant.Reduce.Part

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}

variable {A : Resolution B h f} {I : Set ℝ} {ξ η : E k}



namespace Part

variable (T : Part A I k)

def cut : X B →L[ℝ] X B := T.put.comp T.get
def rest : X B →L[ℝ] X B := ContinuousLinearMap.id ℝ _ - T.cut

lemma cut_apply (u : X B) : T.cut u = T.put (T.get u) := rfl
lemma rest_apply (u : X B) : T.rest u = u - T.put (T.get u) := rfl

lemma get_rest (u : X B) : T.get (T.rest u) = 0 := by
  rw [rest_apply,map_sub,get_put,sub_self]

lemma get_zero (hu : T.get u = 0) {i : ℕ} (hi : A.val i ∈ I) :
    A.coeff i u = 0 := by
  obtain ⟨j,rfl⟩ := T.covers hi
  rw [← T.get_apply,hu]; rfl

lemma rest_out (u : X B) {i : ℕ} (hi : A.val i ∉ I) :
    A.coeff i (T.rest u) = A.coeff i u := by
  rw [rest_apply,map_sub,T.outside hi,sub_zero]

lemma image_get (ξ : E k) (i : Fin k) :
    T.get (T.image ξ) i = A.val (T.ix i)*ξ i := by
  rw [get_apply,A.diagonal (T.acts ξ),← get_apply,get_put]

lemma image_cut (ξ : E k) : T.put (T.get (T.image ξ)) = T.image ξ := by
  rw [put_apply]
  conv_rhs => rw [image_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [image_get,mul_comm,smul_smul]

end Part

lemma compact_equiv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {M : Y →L[ℝ] Y} (ha : 0 < a)
    (hc : IsCompactOperator (M - a • ContinuousLinearMap.id ℝ Y))
    (hi : ∀ v, M v = 0 → v = 0) : Function.Bijective M := by
  obtain ⟨hf,hj⟩ := fredholm ha hc
  let := hf.finite_coker
  exact M.bijective_of_injective_of_index_eq_zero ((injective_iff_map_eq_zero M).mpr hi) hj

def equivalence {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (M : Y →L[ℝ] Y) (hb : Function.Bijective M) : Y ≃L[ℝ] Y :=
  ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2)

namespace Part
variable (T : Part A (Icc (-a) a) k)

def shifted : X B →L[ℝ] X B :=
  L (h^3) A.base + h • (S B).comp ((2*a) • T.cut)

lemma shifted_eq : T.shifted v = h • S B p ↔ Acts h A.base v (p - (2*a) • T.cut v) := by
  unfold shifted Acts
  rw [add_apply,smul_apply,ContinuousLinearMap.comp_apply,smul_apply,map_sub,smul_sub,
    eq_sub_iff_add_eq]

lemma shifted_low (ha : 0 < a) (hv : T.shifted v = h • S B p) (hp : T.get p = 0) :
    T.get v = 0 := by
  ext i
  have hl := A.diagonal (T.shifted_eq.mp hv) (T.ix i)
  rw [map_sub,map_smul,smul_eq_mul,T.get_zero hp (T.mem i),cut_apply,
    ← get_apply,← get_apply,get_put] at hl
  have h0 : 0 < A.val (T.ix i) + 2*a := by linarith [(T.mem i).1]
  exact (mul_eq_zero.mp (show (A.val (T.ix i) + 2*a) * T.get v i = 0 by linarith)).resolve_left h0.ne'

lemma shifted_bij (ha : 0 < a) : Function.Bijective T.shifted := by
  apply compact_equiv (pow_pos A.pos 3)
  · let F := (h • ((2*a) • T.cut)) - ContinuousLinearMap.mul ℝ (X B) (V (h^3) A.base)
    have he : T.shifted - h^3 • ContinuousLinearMap.id ℝ (X B) = (S B).comp F := by
      ext v x
      simp only [shifted,sub_apply,add_apply,smul_apply,ContinuousLinearMap.id_apply,L_apply,
        ContinuousLinearMap.comp_apply,F,map_sub,map_smul,ContinuousLinearMap.mul_apply']
      abel_nf
    rw [he]
    exact (S_compact B).comp_clm F
  intro w hw
  have hw' : T.shifted w = h • S B 0 := by simp [hw]
  have hz := T.shifted_low ha hw' (map_zero _)
  have hA := T.shifted_eq.mp hw'
  rw [cut_apply,hz,map_zero,smul_zero,sub_zero] at hA
  apply A.total
  intro i
  by_cases hi : A.val i ∈ Icc (-a) a
  · exact T.get_zero hz hi
  have hne : A.val i ≠ 0 := fun h0 => hi (h0 ▸ show (0:ℝ) ∈ Icc (-a) a from ⟨by linarith,ha.le⟩)
  exact (mul_eq_zero.mp ((A.diagonal hA i).symm.trans (map_zero _))).resolve_left hne

end Part


end Corner.Reduce

