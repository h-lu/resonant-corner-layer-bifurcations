module
public import Resonant.Folds.Eigen

/-! Real Fredholm alternatives on continuous fields. The cokernel
is identified using the physical integral, even for algebraic
annihilators of the range. -/
@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {A : Y →L[ℝ] Y}

lemma fredholm (ha : 0 < a) (hc : IsCompactOperator (A - a • ContinuousLinearMap.id ℝ Y)) :
    A.IsFredholm ∧ A.index = 0 := by
  let T := a • ContinuousLinearMap.id ℝ Y
  have ht : T.IsFredholm := ContinuousLinearMap.IsFredholm.id.smul ha.ne'
  have h : IsCompactOperator (A-T) := hc
  have hf := ht.add_of_isCompactOperator h
  have hi := ContinuousLinearMap.index_add_of_isCompactOperator ht h
  rw [add_sub_cancel] at hf hi
  exact ⟨hf,hi.trans ((ContinuousLinearMap.index_smul _ ha.ne').trans
    ContinuousLinearMap.index_id)⟩

omit [CompleteSpace Y] in
lemma index0_dim (hi : A.index = 0) :
    Module.finrank ℝ A.ker = Module.finrank ℝ (Y ⧸ A.range) := by
  rw [ContinuousLinearMap.index_def,LinearMap.index_eq_finrank_sub,sub_eq_zero] at hi
  exact Nat.cast_injective (R := ℤ) hi

omit [CompleteSpace Y] in
lemma onto_inv (hf : A.IsFredholm) (hi : A.index = 0) (hs : Function.Surjective A) :
    A.IsInvertible :=
  ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mpr
    ⟨hf,A.bijective_of_surjective_of_index_eq_zero hf.finite_ker hs hi⟩

end

lemma L_fredholm (ha : 0 < a) (u : X B) : (L a u).IsFredholm ∧ (L a u).index = 0 := by
  apply fredholm ha
  rw [L,op,sub_right_comm,sub_self,zero_sub]
  exact ((S_compact B).comp_clm (ContinuousLinearMap.mul ℝ (X B) (V a u))).neg

def covector (a : ℝ) (u v : X B) := pair B (V a u*v)

lemma kernel_eq (hv : L a u v = 0) : S B (V a u*v) = a • v :=
  (sub_eq_zero.mp hv).symm

lemma covector_S (hv : L a u v = 0) (w : X B) :
    covector a u v (S B w) = a * pair B v w := by
  rw [covector,← S_symmetric,kernel_eq hv,map_smul,smul_apply,smul_eq_mul]

lemma covector_L (hv : L a u v = 0) (w : X B) : covector a u v (L a u w) = 0 := by
  rw [L_apply,map_sub,map_smul,covector_S hv,smul_eq_mul,covector,pair_mul,sub_self]

lemma covector_ker (hv : L a u v = 0) : (L a u).range ≤ (covector a u v).ker := by
  rintro _ ⟨w,rfl⟩
  exact covector_L hv w

def nullDual (a : ℝ) (u : X B) :
    (L a u).ker →ₗ[ℝ] ((X B ⧸ (L a u).range) →ₗ[ℝ] ℝ) where
  toFun v := (L a u).range.liftQ (covector a u v.val).toLinearMap (covector_ker v.2)
  map_add' := by
    intro v w
    apply LinearMap.ext
    intro q
    obtain ⟨x,rfl⟩ := (L a u).range.mkQ_surjective q
    change covector a u (v.val+w.val) x = covector a u v.val x + covector a u w.val x
    rw [covector,covector,covector,mul_add,map_add,add_apply]
  map_smul' := by
    intro r v
    apply LinearMap.ext
    intro q
    obtain ⟨x,rfl⟩ := (L a u).range.mkQ_surjective q
    change covector a u (r • v.val) x = r • covector a u v.val x
    rw [covector,covector,mul_smul_comm,map_smul,smul_apply]

lemma nullDual_onto (ha : 0 < a) (u : X B) : Function.Surjective (nullDual a u) := by
  obtain ⟨hf,hi⟩ := L_fredholm ha u
  have := hf.finite_ker
  have := hf.finite_coker
  have he : Module.finrank ℝ (L a u).ker =
      Module.finrank ℝ ((X B ⧸ (L a u).range) →ₗ[ℝ] ℝ) := by
    rw [Module.finrank_linearMap,Module.finrank_self,mul_one,index0_dim hi]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  by_contra hn
  have hne : v.val ≠ 0 := fun h => hn (Subtype.ext h)
  have h : covector a u v.val (S B v.val) = 0 := by
    exact DFunLike.congr_fun hv ((L a u).range.mkQ (S B v.val))
  rw [covector_S v.2] at h
  exact (mul_pos ha (pair_pos hne)).ne' h

lemma annihilator (ha : 0 < a) (l : X B →ₗ[ℝ] ℝ) (hl : ∀ w, l (L a u w) = 0) :
    ∃ v, L a u v = 0 ∧ ∀ x, l x = covector a u v x := by
  have he : (L a u).range ≤ l.ker := by
    rintro _ ⟨w,rfl⟩
    exact hl w
  obtain ⟨v,hv⟩ := nullDual_onto ha u ((L a u).range.liftQ l he)
  exact ⟨v,v.2,fun x => (DFunLike.congr_fun hv ((L a u).range.mkQ x)).symm⟩

end Corner.Folds
