module
public import Resonant.FluxSeries.Order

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


lemma multiply (hv : Calibrated v) (he : Shear.Error n W) (hx : Truncated.Bundle X) :
    Order n (fun q => coef W q (X q)) := by
  obtain ⟨m,B,hB,h⟩ := he
  obtain ⟨C,hC,g⟩ := (hx.finite hv).bound (m+2)
  refine ⟨B*C,by positivity,?_⟩
  filter_upwards [toward.eventually h] with q hh _ z x
  have ht := hh (z,x)
  have hg := g q z x
  rw [pow_add] at hg
  simp only [norm_mul,coef,Complex.norm_real,Real.norm_eq_abs]
  have hk := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (1+|z|)^2*‖X q z x‖ from mul_nonneg (sq_nonneg _) (norm_nonneg _))
  simp only [Shear.width] at hk
  have hp := q.pos
  linarith only [hk,mul_le_mul_of_nonneg_left hg (show 0 ≤ B*q.h^n by positivity)]

lemma cutoff (hv : Calibrated v) (hm : ModelSmooth M) (hx : Truncated.Bundle X) (n : ℕ) :
    Order n (fun q => coef (fun h p => switch M h p.1 - 1) q (X q)) := by
  obtain ⟨C,hC,h⟩ := hx.exterior hv 2 n
  refine ⟨C,hC,?_⟩
  filter_upwards [h,toward.eventually Strip.log_pos] with q hh hr _ z x
  obtain ⟨hs,hu,ht⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.1 (z/Rlog q.h)
  simp only [coef,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rcases le_total |z| (Rlog q.h) with ha|ha
  · rw [switch,ht (by rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]; exact ha),
      sub_self,abs_zero,zero_mul,mul_zero]
    exact mul_nonneg hC.le (pow_nonneg q.pos.le n)
  have hb : |switch M q.h z - 1| ≤ 1 := abs_le.mpr (by unfold switch; constructor <;> linarith)
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hb)
    (sq_nonneg _)).trans (hh z x ha)


end Corner.FluxSeries
