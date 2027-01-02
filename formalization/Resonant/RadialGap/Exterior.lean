module
public import Resonant.RadialGap.Density

@[expose] public noncomputable section
namespace Corner.RadialGap
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}
open ShellRadial
variable {φ η : Line} {j : ℕ}
open RadialGround
variable {δ ε M C : ℝ} {κ : Line → ℝ}
open Compression
variable {δ' : ℝ}

lemma external_low (hu : Counting.Lower (shell N) R c C h)
    (hV : radialPotential (R h) h V₀) (hw : w ∈ sphere N) (hh : h*(C+δ) ≤ c/5)
    (ht : t ∈ spanR \ window (shell N)) : δ ≤ V₀ (1+t) := by
  have hs : (1:ℝ)/5 ≤ |t| := le_of_not_ge fun he => ht.2 (abs_le.mp he)
  have hr := inner_band (shifted ht.1)
  have hz := hu.low _ (scale_closed hw hr)
  rw [← Z_eq hV hw ht.1,atR hw]
  apply le_trans _ hz
  rw [weight,show (shell N).q ((1+t) • w) = t by
    change ‖(1+t) • w‖ - 1 = t
    rw [scale_norm hw hr]; ring]
  have hb : C+δ ≤ c * (|t| / h) := by
    rw [← mul_div_assoc,le_div_iff₀ hu.pos,mul_comm (C+δ)]
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hs hu.small.le])
  linarith [hu.small]

lemma compare_center (hu : Counting.Lower (shell N) R c C h)
    (hV : radialPotential (R h) h V₀) (hc : ContinuousOn V₀ band)
    (hw : w ∈ sphere N) (hh : h*(C+δ) ≤ c/5) (hf : Profile f) :
    (∫ t in window (shell N), (1+t)^(N-1)*excess h δ V₀ f (1+t)) ≤
      radialInt N (excess h δ V₀ f) := by
  rw [radialInt,← sub_nonneg,← setIntegral_sdiff (t := window (shell N)) measurableSet_Icc
    (excess_int N hc hf h δ) (window_sub N)]
  apply setIntegral_nonneg (measurableSet_Ioo.diff measurableSet_Icc)
  intro t ht
  have hz := external_low hu hV hw hh ht
  have hp := band_pos (inner_band (shifted ht.1))
  apply mul_nonneg (pow_nonneg hp.le _)
  simp only [excess,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
  exact sub_nonneg.mpr (le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (mul_self_nonneg _))
    (mul_le_mul_of_nonneg_right hz (mul_self_nonneg _)))


end Corner.RadialGap
