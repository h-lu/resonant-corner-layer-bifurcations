module
public import Resonant.Prescription.Contour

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

structure Readout (χ : ScalarChart N) (F : ℝ → ℂ → ℂ) (R t : ℝ) : Prop where
  pos : 0 < R
  disk : DiskAt F χ.m t R
  small : |χ.m t| < R^2/2
  smooth : ∀ z : ℂ, ‖z‖ < R → ContDiffAt ℝ ∞ (Function.uncurry F) (t,z)
  real : ∀ y : ℝ, |y| < R → F t y = (χ.μ t y : ℂ)

lemma readout (hh : 0 < H) (hg : GraphSpectrum d U H L T r b χ F)
    (ht : |t| ≤ H^r) : Readout χ F (H^b) t := by
  obtain ⟨hd,hs,hf,hm⟩ := hg t (abs_le.mp ht)
  exact ⟨Real.rpow_pos_of_pos hh _,hd,hs.2.2.1,hf,fun _ hy => (hm _ hy).1⟩

namespace Readout
variable (h : Readout χ F R t)
include h

lemma mid_reg : ContDiffAt ℝ ∞ (mid R F χ.m) t :=
  mid_smooth h.pos h.small h.disk.1 h.smooth

lemma magnitude (hy : y^2 = -χ.m t) : |y| < R := by
  have := h.pos
  nlinarith [h.small,neg_le_abs (χ.m t),sq_abs y]

lemma average (hy : y^2 = -χ.m t) :
    mid R F χ.m t = (χ.μ t y + χ.μ t (-y))/2 := by
  have hh := h.magnitude hy
  rw [mid_pair h.pos h.small h.disk (u := y) (by exact_mod_cast hy),h.real _ hh,
    ← Complex.ofReal_neg,h.real (-y) (by simpa only [abs_neg])]
  norm_cast

lemma vanishes (hz : χ.m t = 0) : mid R F χ.m t = 0 := by
  rw [mid_pair h.pos h.small h.disk (u := 0) (by simp [hz]),neg_zero,h.disk.2.1]
  simp

end Readout

lemma signed_difference (he : RootEstimates d H t L ε χ) (hy : y^2 = -χ.m t)
    (hp : 0 < χ.s t) :
    χ.μ t y - χ.μ t (-y) = 4*y / Real.sqrt (χ.s t) := by
  have aux (x : ℝ) (hx : 0 < x) (hx' : x^2 = -χ.m t) :
      χ.μ t x - χ.μ t (-x) = 4*x / Real.sqrt (χ.s t) := by
    have hn : χ.m t < 0 := by linarith [sq_pos_of_pos hx]
    have hl : 0 < χ.μ t x :=
      pos_of_mul_pos_left ((he.1 x hx').2.2 hx.ne') hx.le
    have hr := (he.1 (-x) (by rwa [neg_sq])).2.2 (neg_ne_zero.mpr hx.ne')
    rw [mul_neg] at hr
    have hh : χ.μ t (-x) < 0 := neg_of_mul_neg_left (neg_pos.mp hr) hx.le
    have hs := (he.2 hn).2
    rw [← hx',Real.sqrt_sq hx.le,ScalarChart.normalized] at hs
    apply (sq_eq_sq₀ (sub_nonneg.mpr (hh.le.trans hl.le)) (by positivity)).mp
    rw [hs,div_pow,Real.sq_sqrt hp.le,mul_pow,hx']
    ring
  rcases lt_trichotomy 0 y with h|h|h
  · exact aux y h hy
  · simp [← h]
  have hs := aux (-y) (neg_pos.mpr h) (by rwa [neg_sq])
  rw [neg_neg,mul_neg,neg_div] at hs
  linarith only [hs]

end Corner.Prescription
