module
public import Resonant.Physical.Result

/-! A strictly negative direction and a codimension-one estimate
give exactly one negative eigenvalue counted by the R2 classical modes. -/
public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1100000
variable {U : Family N} {p : Setup d U h 1 1}
open scoped Pointwise

lemma not_zero (p : Setup d U h 1 1) {z : Space p.geom} (hz : z ≠ 0) : 0 < ‖p.K z‖ :=
  norm_pos_iff.mpr (fun he => hz (p.K_inj (he.trans (map_zero _).symm)))

lemma first_neg (A : Physical.Expansion p) {z : Space p.geom} (hz : p.Q z z < 0) :
    A.val 0 < 0 := by
  have hu : z ≠ 0 := by rintro rfl; simp at hz
  have hp := not_zero p hu
  refine lt_of_le_of_lt ((A.minmax 0).2 ?_) (div_neg_of_neg_of_pos hz (sq_pos_of_pos hp))
  refine ⟨Submodule.span ℝ {z},by rw [finrank_span_singleton hu],?_⟩
  intro v hv
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
  simp only [map_smul,smul_apply,smul_eq_mul,Pi.one_apply,one_mul,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs]
  apply le_of_eq
  field_simp

lemma second_nonneg (A : Physical.Expansion p) (L : Space p.geom →L[ℝ] ℝ)
    (hc : ∀ v, L v = 0 → 0 ≤ p.Q v v) : 0 ≤ A.val 1 := by
  by_contra! h
  obtain ⟨W,hw,he⟩ := (A.minmax 1).1
  let l : W →ₗ[ℝ] ℝ := L.toLinearMap.comp W.subtype
  have hi : Function.Injective l := by
    intro x y hxy
    apply sub_eq_zero.mp
    let v := x-y
    have hv : L v = 0 := by
      change L x.1 = L y.1 at hxy
      change L (x.1-y.1) = 0
      rw [map_sub,hxy,sub_self]
    by_contra hn
    have hp := not_zero p (z := v.1) (fun h => hn (Subtype.ext h))
    have hlt := (he v v.2).trans_lt (mul_neg_of_neg_of_pos h (sq_pos_of_pos hp))
    rw [Pi.one_apply,one_mul] at hlt
    exact (hc v hv).not_gt hlt
  have := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_self] at this
  omega

lemma index (p : Setup d U h 1 1) {z : Space p.geom}
    (hz : p.Q z z < 0) (L : Space p.geom →L[ℝ] ℝ) (hc : ∀ v, L v = 0 → 0 ≤ p.Q v v) :
    Count d h (U h) (Iio 0) 1 := by
  obtain ⟨A⟩ := expansion p
  obtain ⟨e,he,hv⟩ := A.realize
  have h₀ := first_neg A hz
  have h₁ := second_nonneg A L hc
  have hs : A.val ⁻¹' Iio 0 = {0} := by
    ext i
    cases i with
    | zero => simp [h₀]
    | succ i =>
      have h := h₁.trans (A.mono (by omega : 1 ≤ i+1))
      simp [not_lt.mpr h]
  have hcount := A.count bddAbove_Iio he (A.ortho_fields hv) (S := Iio 0)
  rw [hs,Set.ncard_singleton] at hcount
  exact (count_iff _ _).mpr hcount

end Corner.Outside
