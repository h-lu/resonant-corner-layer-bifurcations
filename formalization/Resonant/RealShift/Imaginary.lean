module
public import Resonant.RealShift.Pair

@[expose] public noncomputable section
namespace Corner.RealShift
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open Harmonics Ripple Pencil TransportFlow
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {Z : Peel.Entries} {A : RaySeries.Terms} {e : RaySeries.Shifts} {P : RaySeries.Powers}
  {B D : ℝ → Wave} {Q : Action} {i j n m l : ℕ} {h k C b t a z x : ℝ}
  {f g u w : Wave} {q : Window v M} {X Y : Window v M → Wave}
  {d r : Window v M → ℂ} {I J : Axis} {α β : ℂ}
open Truncated
variable {T : ℕ → Strip.Field} {W : ℝ → Strip.Field} {R : Axis → Action}
open Flux FluxSeries
variable {G : Axis → Wave} {ε K : ℝ} {y : Meridian.graph S.A} {Y₀ : Axis → H}


def allowance (K : ℝ) := 4 * K * baseSize^2 / (period/2)

lemma nonneg (hK : 0 ≤ K) : 0 ≤ allowance K := by
  have h := Meridian.positive
  unfold allowance
  positivity

lemma imaginary (hv : Calibrated v) (hs : S.L.potential = v.lower) (hd : Valid M h)
    (H : ComplexTrial v M S h a ε α u G) (hu : Sized u h K)
    (hn : 1/2 ≤ waveNorm u ^ 2) : |α.im| ≤ allowance K * ε := by
  have ht := (Complex.abs_im_le_norm _).trans (pair hv hs hd H hu)
  rw [Complex.sub_im,real_form hd,zero_sub,abs_neg,Complex.mul_im,Complex.ofReal_im,
    mul_zero,zero_add,Complex.ofReal_re,abs_mul,abs_of_nonneg (sq_nonneg ‖rep u‖)] at ht
  have hp := Meridian.positive
  have he : period/2 ≤ ‖rep u‖^2 := by
    rw [(Meridian.read (Meridian.mem H.rapid)).norm_sq,div_eq_mul_one_div period]
    exact mul_le_mul_of_nonneg_left hn hp.le
  apply le_of_mul_le_mul_right _ (half_pos hp)
  exact ((mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ht).trans_eq
    (by unfold allowance; field_simp)

lemma real_total (v : Normal) (M : Cylinder) (h a : ℝ) (u : Wave) (G : Axis → Wave) (α : ℂ) :
    Flux.total v M h 1 (a+α.re) u G =
      Flux.total v M h 1 a u G - α • u + ((α.im:ℂ)*Complex.I) • u := by
  funext z x
  simp only [Flux.total,flatWave,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_add]
  linear_combination - u z x * Complex.re_add_im α


end Corner.RealShift
