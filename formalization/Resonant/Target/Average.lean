module
public import Resonant.Target.Taylor

@[expose] public noncomputable section
namespace Corner.Target
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Control Prescription
variable {F G M S : Controls → Line} {I J : Set ℝ} {r u : Controls}
  {C K D a b c x y t ε η ξ δ ν h L q : ℝ} {H : ℕ → ℝ} {z : Code}
  {N i n k j : ℕ} {p : Pulses N} {d : Data N} {Ξ : ℕ → Controls → ScalarChart N}
  {d₀ J₂ pwr γ T₀ : ℝ} {hh : Down p.H}

def average (m : Line) (c η δ : ℝ) :=
  (∫ y in (-1:ℝ)..1, deriv m (c*δ+y*width δ η))/2

lemma secant (hw : Schedule h c η δ) (he : 0 < η)
    (hm : ∀ t, |t| ≤ h → ContDiffAt ℝ ∞ (M r) t) :
    average (M r) c η δ - deriv (M r) 0 + 2*a^2*(c*δ) =
      (2*width δ η)⁻¹ *
        (adjustedValue M a r (high c η δ) - adjustedValue M a r (low c η δ)) := by
  have hp := hw.width_pos he
  rw [← div_eq_inv_mul,eq_div_iff (by positivity)]
  have hd := Prescription.difference hw hm
  unfold adjustedValue average
  rw [high,low] at *
  linear_combination hd

lemma average_bound (hw : Schedule h c η δ)
    (hm : Motion (Icc (-h) h) M) (hC : 0 < C)
    (hb : ∀ t ∈ Icc (-h) h, Bound (fun r => skew M a r t) C) :
    Bound (fun r => average (M r) c η δ - deriv (M r) 0 + 2*a^2*(c*δ)) (2*C) := by
  rcases le_or_gt η 0 with he|he
  · have ht := hb _ (abs_le.mp hw.center_lt.le)
    refine (ht.mono (by linarith : C ≤ 2*C)).congr ?_
    refine fun _ _ _ _ => Eventually.of_forall fun _ => ?_
    simp [average,skew,width_zero he]
    ring
  have hp := hw.width_pos he
  have hz : 0 ∈ Icc (-h) h := abs_le.mp (by rw [abs_zero]; exact (abs_nonneg _).trans hw.left.le)
  have hd := hm.adjusted_bound (convex_Icc _ _) hz hC hb
    (abs_le.mp hw.right.le) (abs_le.mp hw.left.le)
  have hv := PulsePrep.scale_box (Bound.real.mp hd) (2*width δ η)⁻¹
  rw [show high c η δ - low c η δ = 2*width δ η by unfold high low; ring,
    abs_of_pos (show 0 < (2*width δ η)⁻¹ by positivity),abs_of_pos (by positivity :
      0 < 2*width δ η),mul_comm (2*C),inv_mul_cancel_left₀ (by positivity)] at hv
  refine (Bound.real.mpr hv).congr ?_
  intro r u hr hu
  filter_upwards [hm.smooth r u hr hu] with b hb
  exact secant hw he (fun _ ht => hb _ (abs_le.mp ht))


end Corner.Target
