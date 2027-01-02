module
public import Resonant.Target.Local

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

def averageValue (m : Line) (c η δ : ℝ) :=
  (m (high c η δ) + m (low c η δ))/2

def target (a η δ : ℝ) := a^2*δ^2*min η 0

lemma target_size (a ε ν : ℝ) (he : |η| ≤ 1) :
    |target a η (ε*ν)| ≤ a^2*ε^2*ν^2 := by
  have h : |min η 0| ≤ 1 :=
    abs_le.mpr ⟨le_min (abs_le.mp he).1 (by norm_num),(min_le_right _ _).trans zero_le_one⟩
  rw [target,abs_mul,abs_of_nonneg (by positivity : 0 ≤ a^2*(ε*ν)^2),mul_pow,← mul_assoc]
  exact mul_le_of_le_one_right (by positivity) h

namespace Local
variable (hM : Local M a ν ε L ξ)
include hM

lemma average_value (hc : |c| ≤ 1) (he : |η| ≤ 1) :
    Bound (fun r => averageValue (M r) c η (ε*ν) - M r 0) (6*speed a L ε*ε*ν^2) := by
  have hw := hM.schedule hc he
  have h := ((hM.value (abs_le.mp hw.right.le)).add (hM.value (abs_le.mp hw.left.le))).div
    (two_pos : (0:ℝ) < 2)
  rw [add_self_div_two] at h
  exact h.eq fun r => by unfold averageValue; ring

lemma average_slope (hc : |c| ≤ 1) (he : |η| ≤ 1) :
    Bound (fun r => (average (M r) c η (ε*ν) - deriv (M r) 0 + 2*a^2*(c*(ε*ν))) / ν)
      (12*ξ*ε) := by
  have h := (average_bound (hM.schedule hc he) hM.motion
    (mul_pos (mul_pos (by norm_num) hM.tol) hM.positive) (fun _ ht => hM.error ht)).div hM.scale
  refine h.mono (le_of_eq ?_)
  have hn := hM.scale.ne'
  field_simp
  ring

lemma first_row {R : Controls → ℝ} (hc : |c| ≤ 1) (he : |η| ≤ 1)
    (hs : Bound (fun r => S r (c*(ε*ν))) C) (hr : Bound R D) :
    Bound (fun r => (averageValue (M r) c η (ε*ν) -
      target a η (ε*ν)*S r (c*(ε*ν)) - M r 0) * R r)
      (2*((6*speed a L ε*ε + a^2*ε^2*C)*ν^2*D)) := by
  have h₁ := (hs.left (target a η (ε*ν))).mono
    (mul_le_mul_of_nonneg_right (target_size a ε ν he) hs.nonneg)
  have h := ((hM.average_value hc he).sub h₁).mul hr
  refine (h.mono (le_of_eq ?_)).eq fun r => ?_
  · ring
  · ring

lemma second_row (hc : |c| ≤ 1) (he : |η| ≤ 1)
    (hs : Bound (fun r => deriv (S r) (c*(ε*ν))) C) :
    Bound (fun r => (average (M r) c η (ε*ν) -
      target a η (ε*ν)*deriv (S r) (c*(ε*ν)))/ν - deriv (M r) 0/ν + 2*a^2*ε*c)
      (12*ξ*ε + a^2*ε^2*C*ν) := by
  have h₁ := (hs.left (target a η (ε*ν))).mono
    (mul_le_mul_of_nonneg_right (target_size a ε ν he) hs.nonneg)
  have h := (hM.average_slope hc he).sub (h₁.div hM.scale)
  have hn := hM.scale.ne'
  refine (h.mono (le_of_eq ?_)).eq fun r => ?_
  · field_simp
  · field_simp
    ring

end Local


end Corner.Target
