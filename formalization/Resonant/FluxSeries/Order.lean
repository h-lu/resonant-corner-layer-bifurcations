module
public import Resonant.Truncated.Residual

@[expose] public noncomputable section
namespace Corner.FluxSeries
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


def Order (n : ℕ) (X : Window v M → Wave) :=
  ∃ C > 0, ∀ᶠ q in Ripple.limit v M, q.t = 1 → Flux.Major (X q) (C*q.h^n)

namespace Order

lemma congr (hx : Order n X) (he : ∀ q : Window v M, q.t = 1 → Y q = X q) :
    Order n Y := by
  obtain ⟨C,hC,h⟩ := hx
  exact ⟨C,hC,h.mono fun q hq ht => by rw [he q ht]; exact hq ht⟩

lemma add (hx : Order n X) (hy : Order n Y) : Order n (fun q => X q + Y q) := by
  obtain ⟨A,hA,h⟩ := hx
  obtain ⟨B,hB,g⟩ := hy
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [h,g] with q hh hg ht z x
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans ?_
  rw [mul_add,add_mul]
  exact add_le_add (hh ht z x) (hg ht z x)

lemma mode (hx : Order n X) : Order n (fun q => q.mode (X q)) := by
  obtain ⟨A,hA,h⟩ := hx
  refine ⟨A,hA,?_⟩
  filter_upwards [h] with q hh ht z x
  simpa only [Window.mode,Pi.mul_apply,Meridian.angular,norm_mul,q.unit,mul_one] using hh ht z x

lemma shift (hx : Order n X) : Order (n+1) (fun q => (q.h:ℂ) • X q) := by
  obtain ⟨A,hA,h⟩ := hx
  refine ⟨A,hA,?_⟩
  filter_upwards [h] with q hh ht z x
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg q.pos.le]
  rw [mul_left_comm,pow_succ' q.h,mul_left_comm A]
  exact mul_le_mul_of_nonneg_left (hh ht z x) q.pos.le

lemma relax (hx : Order (n+1) X) : Order n X := by
  obtain ⟨A,hA,h⟩ := hx
  exact ⟨A,hA,h.mono fun q hh ht => Flux.major_of_le (hh ht) (by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg q.pos.le n) q.small) hA.le)⟩

lemma sum {Y : Window v M → Axis → Wave} (h : ∀ j, Order n (fun q => Y q j)) :
    Order n (fun q => ∑ j, Y q j) := by
  simp_rw [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

lemma bundle (hv : Calibrated v) (hx : Truncated.Bundle X) (n : ℕ) :
    Order n (fun q => (q.h:ℂ)^n • X q) := by
  obtain ⟨C,hC,h⟩ := (hx.finite hv).bound 2
  refine ⟨C,hC,Eventually.of_forall fun q _ z x => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg q.pos.le]
  rw [mul_left_comm,mul_comm C]
  exact mul_le_mul_of_nonneg_left (h q z x) (pow_nonneg q.pos.le _)

end Order


end Corner.FluxSeries
