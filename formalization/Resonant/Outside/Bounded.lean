module
public import Resonant.Outside.Truncation

/-! The signed-cubic optimizer is nonnegative and essentially bounded.
No boundary regularity of the optimizer is used in these estimates. -/
public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000

lemma positive_objective (hd : Geometry d) : ∃ y : Space hd, 0 < objective y := by
  obtain ⟨z,hz⟩ := classical hd (f := fun _ => 1) (fun _ _ => contDiffAt_const)
  have he : objective z = volume.real d.Ω := by
    rw [objective,cube,J_val]
    have he' : (∫ x in d.Ω, W1p.value z x ^ 3) = ∫ _x in d.Ω, (1:ℝ) :=
      integral_congr_ae (hz.1.mono fun x hx => by change W1p.value z x = 1 at hx; exact (congrArg (·^3) hx).trans (one_pow _))
    rw [he',setIntegral_const,smul_eq_mul,mul_one]
  exact ⟨z,he.symm ▸ (ENNReal.toReal_pos (hd.isOpen.measure_pos _ hd.interior_nonempty).ne'
    hd.bounded.measure_lt_top.ne)⟩

lemma maximize (A : Operator hd) (T : Embedding hd) : ∃ z, Maximizer A.energy z :=
  maximizing T A.energy (positive_objective hd)

namespace Maximizer
variable {A : Operator hd} (hz : Maximizer A.energy z) (T : Embedding hd)
include hz T

lemma equation (w : Space hd) : A.form z w = mixed z w := (hz.pair T w).1

lemma nonneg : ∀ᵐ x ∂volume.restrict d.Ω, 0 ≤ J hd z x := by
  have h : ∀ᵐ x ∂volume.restrict d.Ω, J hd (-z) x ≤ 0 := by
    apply A.nonpos
    intro w hw
    rw [map_neg,neg_apply,hz.equation T,neg_nonpos,mixed]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hw] with x hx
    exact mul_nonneg (sq_nonneg _) hx
  rw [map_neg] at h
  filter_upwards [h,Lp.coeFn_neg (J hd z)] with x hx hx'
  rwa [hx',Pi.neg_apply,neg_nonpos] at hx

omit hz in
lemma mixed_cut {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    mixed z (cut (threshold_pos hR (n+1)) z) ≤
      16*4^n * ‖T.L (cut (threshold_pos hR n) z)‖^3 := by
  rw [mixed,T.cut_norm,← integral_const_mul]
  refine integral_mono_ae (integrable_mixed T _ _) ((T.int_cut (threshold_pos hR n) z).const_mul _) ?_
  filter_upwards [cut_value (threshold_pos hR (n+1)) z] with x hx
  rw [hx]
  exact threshold_estimate hR n _

lemma bounded : ∃ R > 0, ∀ᵐ x ∂volume.restrict d.Ω, ‖J hd z x‖ ≤ R := by
  obtain ⟨C,hC,h⟩ := T.estimate A.energy
  obtain ⟨R,hR,hr⟩ := T.small_cut z (1/(16*(C*16))) (by positivity)
  let Y n := ‖T.L (cut (threshold_pos hR n) z)‖
  have h0 : Y 0 ≤ 1/(16*(C*16)) := by
    simpa only [Y,threshold,pow_zero,div_one,two_mul,add_sub_cancel_left] using hr
  have hu (n) : Y (n+1)^2 ≤ C*16*4^n * Y n^3 := by
    refine (h _).trans ?_
    rw [mul_assoc C,mul_assoc C]
    exact mul_le_mul_of_nonneg_left ((A.cut_le _ _).trans
      ((hz.equation T _).trans_le (mixed_cut (z := z) T hR n))) hC.le
  have hp : 0 ≤ 2*R := by positivity
  have hb (n) : ‖T.L (cut hp z)‖ ≤ Y n :=
    T.cut_mono _ _ (sub_le_self _ (by positivity)) z
  have he := iteration (by positivity : 0 < C*16) (fun _ => norm_nonneg _) hb hu h0
  have he' := norm_eq_zero.mp (le_antisymm he (norm_nonneg _))
  have hae := T.cut_ae hp z
  rw [he'] at hae
  refine ⟨2*R+1,by positivity,?_⟩
  filter_upwards [hae,Lp.coeFn_zero ℝ 3 (volume.restrict d.Ω),hz.nonneg T] with x hx hx' hn
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  have hh : J hd z x - 2*R ≤ 0 := (le_max_left ..).trans_eq (hx.symm.trans hx')
  linarith

end Maximizer
end Corner.Outside
