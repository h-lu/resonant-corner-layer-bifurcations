module
public import Resonant.Outside.Maximum

/-! The cubic integral is continuous on L³, with no differentiability
of the positive-part operation needed. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}

lemma int_quadratic (hu : MemLp u 3 (volume.restrict d.Ω))
    (hv : MemLp v 3 (volume.restrict d.Ω)) :
    Integrable (fun x => u x^2 * v x) (volume.restrict d.Ω) := by
  have : ENNReal.HolderTriple 3 3 (3/2) :=
    ENNReal.HolderTriple.of_toReal (by constructor <;> norm_num)
  have : ENNReal.HolderTriple (3/2) 3 1 :=
    ENNReal.HolderTriple.of_toReal (by constructor <;> norm_num)
  have hh : MemLp (u*u) (3/2) (volume.restrict d.Ω) := hu.mul hu
  simpa only [sq,Pi.mul_def] using hh.integrable_mul hv

lemma int_cube (hu : MemLp u 3 (volume.restrict d.Ω)) :
    Integrable (fun x => u x^3) (volume.restrict d.Ω) := by
  simpa only [show (3:ℕ) = 2+1 by rfl, pow_succ] using int_quadratic hu hu

lemma int_abs_cube (hu : MemLp u 3 (volume.restrict d.Ω)) :
    Integrable (fun x => |u x|^3) (volume.restrict d.Ω) := by
  simpa using hu.integrable_norm_rpow (by norm_num) (by norm_num)

lemma norm_cube (f : Third d) : ‖f‖^3 = ∫ x in d.Ω, |f x|^3 := by
  rw [Lp.norm_def,MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) (Lp.memLp f)]
  have h₀ : 0 ≤ ∫ x in d.Ω, |f x|^3 := integral_nonneg fun x => by positivity
  norm_num
  rw [ENNReal.toReal_ofReal (by positivity)]
  simpa using Real.rpow_inv_natCast_pow h₀ (by decide : (3:ℕ) ≠ 0)

def signed (f : Third d) := ‖Lp.posPart f‖^3 - ‖Lp.posPart (-f)‖^3

lemma continuous_signed (d : Data N) : Continuous (signed (d := d)) :=
  (Lp.continuous_posPart.norm.pow 3).sub ((Lp.continuous_posPart.comp continuous_neg).norm.pow 3)

lemma signed_eq (f : Third d) : signed f = cube d f := by
  rw [signed,norm_cube,norm_cube,← integral_sub (int_abs_cube (Lp.memLp _))
    (int_abs_cube (Lp.memLp _)),cube]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_posPart f,Lp.coeFn_posPart (-f),Lp.coeFn_neg f] with x hx hy hz
  rw [hx,hy,hz,Pi.neg_apply]
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonneg (neg_nonneg.mpr h)]
    simp; ring
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h]
    simp

structure Embedding (hd : Geometry d) where
  L : Space hd →L[ℝ] Third d
  compact : IsCompactOperator L
  ae : ∀ z, ⇑(L z) =ᵐ[volume.restrict d.Ω] ⇑(J hd z)

namespace Embedding
variable (T : Embedding hd)
include T

lemma mem (z : Space hd) : MemLp (J hd z) 3 (volume.restrict d.Ω) :=
  (Lp.memLp _).ae_eq (T.ae z)

lemma eq (z : Space hd) : signed (T.L z) = cube d (J hd z) := by
  rw [signed_eq,cube,cube]
  exact integral_congr_ae ((T.ae z).mono fun _ hx => congrArg (· ^ 3) hx)

lemma smul (a : ℝ) (z : Space hd) :
    signed (T.L (a • z)) = a^3 * signed (T.L z) := by
  rw [map_smul,signed_eq,signed_eq,cube,cube,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul a (T.L z)] with x hx
  rw [hx,Pi.smul_apply,smul_eq_mul,mul_pow]

end Embedding
end Corner.Outside
