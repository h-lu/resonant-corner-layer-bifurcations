module
public import Resonant.Locality.Wave

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


lemma times_power {A : ι → ℝ} (hc : Rate R false A) (K : ℝ) :
    ∃ n : ℕ, ∀ᶠ i in R.l, R.h i ^ n * A i ≤ R.h i ^ K := by
  obtain ⟨C,hC,he⟩ := Variation.Growth.finish hc R.scale
  obtain ⟨n,hn⟩ := exists_nat_gt (K + C + 1)
  have ht : Tendsto (fun i => C*R.h i) R.l (𝓝 0) := by simpa using R.zero.const_mul C
  refine ⟨n,?_⟩
  filter_upwards [R.scale,he,ht.eventually (Iic_mem_nhds zero_lt_one)] with i hi hh hl
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hi.1.le n)).trans ?_
  rw [mul_left_comm,← Real.rpow_natCast,← Real.rpow_add hi.1]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2
    (show K+1 ≤ (n:ℝ) + -C by linarith)) hC.le).trans ?_
  rw [Real.rpow_add_one hi.1.ne',mul_left_comm]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hi.1.le _) hl

def FlatOnSet (R : Regime ι) (T : ι → Set (E N)) (Y : ι → Field N) :=
  ∀ K : ℝ, ∀ᶠ i in R.l, ∀ x ∈ T i, |Y i x| ≤ R.h i ^ K

def Reps (d : Data N) (R : Regime ι) (Y W : ι → Field N) :=
  ∀ᶠ i in R.l, Smooth d.closed (W i) ∧ Same d (Y i) (W i)

lemma get_reps (he : ∀ᶠ i in R.l, ∃ g, Smooth d.closed g ∧ Same d (Y i) g) :
    ∃ W, Reps d R Y W := by
  let P := fun i g => Smooth d.closed g ∧ Same d (Y i) g
  refine ⟨fun i => if h : ∃ g, P i g then h.choose else 0,?_⟩
  filter_upwards [he] with i hi
  rw [dite_eq_left hi]
  exact hi.choose_spec

namespace Wave
variable (M : Wave R v B D U F S a α Y)
include M

lemma tail : FlatOnSet R (fun i => B.d.closed \ coreTube B.d D (R.h i)) Y := by
  intro K
  obtain ⟨n,hn⟩ := times_power M.cost K
  obtain ⟨c,hc,h⟩ := M.site.confined M.along
  filter_upwards [hn,h,M.event,M.site.regular M.along,
    R.down.eventually (exterior B.ok M.site.label M.site.pos hc n)]
    with i hi he hm h₁ h₂ x hx
  exact (h₂ _ h₁.1 he _ hm.1 _ hm.2 _ (norm_nonneg _)
    (sup_sample B (classical_cont hm.2.1)) x hx.1 hx.2).trans hi

lemma off (hr : 0 < r) : FlatOnSet R (fun _ => B.d.closed \ band B.d D r) Y := by
  intro K
  have hh : Tendsto (fun i => Real.sqrt (R.h i)) R.l (𝓝 0) := by simpa using R.zero.sqrt
  filter_upwards [M.tail K,hh.eventually (Iio_mem_nhds hr)] with i hi he x hx
  exact hi x ⟨hx.1,fun h => hx.2 (strip_sub he h)⟩

lemma space (hW : Reps B.d R Y W) (k : ℕ) : Spatial R false B.d k W := by
  refine (M.jets k).spatial (hW.mono fun _ hi => hi.1) ?_
  filter_upwards [M.read,hW] with i hi he x
  exact (he.2 x.2).symm.trans (hi x)

end Wave

end Corner.Locality
