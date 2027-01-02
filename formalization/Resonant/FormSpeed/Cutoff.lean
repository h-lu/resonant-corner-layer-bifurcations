module
public import Resonant.FormSpeed.Raw

@[expose] public noncomputable section
namespace Corner.FormSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip
variable {p : Plane} {i₀ j₀ : Axis}

open Rayleigh Doublet
open scoped BoundedContinuousFunction
variable {F G : ℝ → Strip.Field} {g f : Wave} {Y Y₁ Y₂ : H} {d z x : ℝ}
  {p₁ : Ripple.Window v M} {X₀ : ℂ × ℂ}
open Band Shear Asymptotics
variable {q : Band.Point} {W : Strip.Field} {u₀ : Point → ℝ}
  {d₁ : Data 2} {D : Set (Corner.E 2)} {U : Family 2}


lemma log_square (h : ℝ) : Rlog h = Real.log h ^ 2 := by
  rw [Rlog,one_div,Real.log_inv,neg_sq]

lemma cutoff_rate (H : Strip.Frame M) (hh : 0 < h) (hl : Real.log h ≤ -1) (z : ℝ) :
    HasDerivAt (fun t => switch M t z)
      (deriv M.cutoff (z/Rlog h) * (-2 * (z/Rlog h) / Real.log h) / h) h := by
  have hn : Real.log h ≠ 0 := by linarith
  have ht : HasDerivAt (fun t => z/Rlog t) ((-2 * (z/Rlog h) / Real.log h) / h) h := by
    simp_rw [log_square]
    have he := (hasDerivAt_const h z).div ((Real.hasDerivAt_log hh.ne').pow 2)
      (show Real.log h ^ 2 ≠ 0 from pow_ne_zero _ hn)
    convert he using 1
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]
    field_simp
    ring
  rw [mul_div_assoc]
  exact ((H.cut.2.1.differentiable (by simp) _).hasDerivAt.comp h ht)

def pulse (M : Cylinder) (q : Point) := q.h * deriv (fun t => switch M t q.p.1) q.h

lemma cutoff_poly (H : Strip.Frame M) : Shear.Poly (pulse M) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-2:ℝ)) (b := 2)).exists_bound_of_continuousOn
    ((contDiff_infty_iff_deriv.mp H.cut.2.1).2.continuous.continuousOn)
  apply dominated (Shear.Poly.const (C*4))
  filter_upwards [Band.pos,Band.tend.eventually
    (Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1)))] with q hp hh
  have hh' : 1 ≤ |Real.log q.h| := by linarith only [hh,neg_le_abs (Real.log q.h)]
  have hr : 0 < Rlog q.h := by
    rw [log_square,← sq_abs]
    exact sq_pos_of_pos (lt_of_lt_of_le one_pos hh')
  have hz : |q.p.1/Rlog q.h| ≤ 2 := by
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
    exact q.inside
  have hu := hC _ (show q.p.1/Rlog q.h ∈ Icc (-2:ℝ) 2 from abs_le.mp hz)
  rw [Real.norm_eq_abs] at hu
  rw [pulse,(cutoff_rate H hp hh _).deriv,mul_div_cancel₀ _ hp.ne',abs_mul]
  refine mul_le_mul hu ?_ (abs_nonneg _) ((abs_nonneg _).trans hu)
  rw [abs_div,abs_mul,abs_neg,abs_of_pos two_pos,div_le_iff₀ (one_pos.trans_le hh')]
  linarith only [hz,hh']


end Corner.FormSpeed
