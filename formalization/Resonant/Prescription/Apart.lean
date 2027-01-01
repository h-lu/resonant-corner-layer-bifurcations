module
public import Resonant.Prescription.Embedding

@[expose] public noncomputable section
namespace Corner.Prescription
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Turning
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c ρ r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}


variable {F : ℝ → ℂ → ℂ}
namespace Scale
variable (h : Scale χ r a c η δ ε)
include h

lemma arc : Arc χ.normalized r (2*a) ε := by
  refine ⟨(abs_nonneg _).trans_lt h.schedule.center_lt,mul_pos two_pos h.speed,
    by linarith only [h.tight],h.curved.smooth,fun t ht => ?_⟩
  rw [show (2*a)^2/2 = 2*a^2 by ring]
  exact h.curved.bound t ht

lemma split_eq (ht : |t| ≤ r) :
    (chart χ F R c η δ).split c η δ t = 4 * Real.sqrt (-χ.normalized t) := by
  rw [h.fact.equation,Real.sqrt_mul (h.pos ht).le]
  simp only [Chart.split,Chart.level,chart,coefficient]
  ring

lemma split_at (hn : η < 0) :
    (chart χ F R c η δ).split c η δ (c*δ) = 4*a*δ*Real.sqrt (-η) := by
  rw [h.split_eq h.schedule.center_lt.le,(h.targets.1 hn.le).1,← mul_neg,
    Real.sqrt_mul (by positivity),Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq h.speed.le,
    Real.sqrt_sq h.schedule.pos.le]
  ring

theorem separation (hn : η < 0) (hH : 0 < H) (hs : s ≤ r) :
    Separation (chart χ F R c η δ) H s c η δ a := by
  have hb := h.schedule.center_lt
  obtain ⟨he,hd⟩ := h.targets.1 hn.le
  have hm := h.arc.maximal hb hd
  have ht : χ.normalized (c*δ) < 0 := he.trans_lt
    (mul_neg_of_pos_of_neg (mul_pos (pow_pos h.speed _) (pow_pos h.schedule.pos _)) hn)
  have hv : HasDerivAt ((chart χ F R c η δ).split c η δ) 0 (c*δ) := by
    have he := (h.curved.smooth _ hb.le).differentiableAt (by simp)
    have hx := ((he.hasDerivAt.neg.sqrt (neg_ne_zero.mpr ht.ne)).const_mul 4)
    rw [hd,neg_zero,zero_div,mul_zero] at hx
    exact hx.congr_of_eventuallyEq ((continuousAt_id.abs.eventually (Iic_mem_nhds hb)).mono
      fun _ hh => h.split_eq hh)
  have hw : HasDerivAt (timeH H) (timeH H (c*δ)) (c*δ) := (Real.hasDerivAt_exp _).const_mul _
  refine ⟨h.split_at hn,fun t hh => ?_,hv,?_,?_⟩
  · rw [h.split_eq (hh.trans hs),h.split_eq hb.le]
    have ht' := (hm.maximal (hh.trans hs)).trans_lt ht
    refine ⟨mul_pos (by norm_num) (Real.sqrt_pos.mpr (neg_pos.mpr ht')),fun hne => ?_⟩
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (neg_nonneg.mpr ht.le)
      (neg_lt_neg (hm.strict _ (hh.trans hs) hne))) (by norm_num)
  · simpa only [mul_zero,add_zero] using! hw.mul hv
  rw [h.split_at hn]
  exact mul_pos (mul_pos hH (Real.exp_pos _)) (mul_pos (mul_pos (mul_pos (by norm_num)
    h.speed) h.schedule.pos) (Real.sqrt_pos.mpr (neg_pos.mpr hn)))

end Scale

end Corner.Prescription
