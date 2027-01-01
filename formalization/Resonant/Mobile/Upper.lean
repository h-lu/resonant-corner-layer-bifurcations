module
public import Resonant.Mobile.Sheet

@[expose] public noncomputable section
namespace Corner.Mobile
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d e : Data N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Data N)} {U V : Refs N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K ε : ℝ}
  {Y : Directions N} {A : Corner.Jets N} {χ χb δ : Line} {Φ Ψ : E N → E N}
variable {ι : Type} {l : Filter ι} {P Q : ι → E N → E N} {X : ι → E N}
  {B : ι → Data N}
open Physical Outside
open Locality

lemma upper (hs : SmoothCompactData S) (hv : Calibrated v) (hb : 0 < b) :
    ∃ c > 0, ∀ d ∈ S, ∀ D, Label d D → ∀ y ∈ d.surface, y ∉ D →
      ∀ s, |s| ≤ b → c ≤ W₀ v d D y s := by
  obtain ⟨a,ha,h⟩ := hs.2.1
  obtain ⟨C,_,hC⟩ := gaps hs 1
  let T := Icc a (max a C) ×ˢ Icc (-b) b
  let F (z : ℝ × ℝ) := z.1 ^ (2/3:ℝ) * v.upper (z.1 ^ (1/3:ℝ) * z.2)
  have hn : T.Nonempty := ⟨(a,0),⟨le_rfl,le_max_left ..⟩,neg_nonpos.mpr hb.le,hb.le⟩
  have hc : ContinuousOn F T :=
    ((continuous_fst.rpow_const fun _ => Or.inr (by norm_num : (0:ℝ) ≤ 2/3)).mul
      (hv.2.1.1.continuous.comp ((continuous_fst.rpow_const fun _ =>
        Or.inr (by norm_num : (0:ℝ) ≤ 1/3)).mul continuous_snd))).continuousOn
  obtain ⟨z,hz,hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hn hc
  refine ⟨F z,mul_pos (Real.rpow_pos_of_pos (ha.trans_le hz.1.1) _) (Away.upper_pos hv _),
    fun d hd D hD y hy hn s h' => ?_⟩
  have hk : d.κ y ≤ C := by
    rw [Data.κ,TauCeti.norm_gradient_eq_norm_fderiv,← norm_iteratedFDeriv_one]
    exact hC _ hd _ hy.1
  rw [Zoom.W_value (hs.1 _ hd) hD hy,ite_eq_right hn]
  exact hm (show (d.κ y,s) ∈ T from
    ⟨⟨(h _ hd).2 _ hy,hk.trans (le_max_right ..)⟩,abs_le.mp h'⟩)

namespace Sheet
variable (H : Sheet v S U)
include H

lemma leading (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D → ∀ y ∈ d.surface, ∀ s, |s| ≤ b →
      |Z d (U d D) h (d.atR y (h*s)) - 2*W₀ v d D y s| ≤ c := by
  obtain ⟨C,hC,h⟩ := H.uniform 0 0 0 0
  filter_upwards [h,Ioo_mem_nhdsGT (by positivity : 0 < (1:ℝ)/b^2),
    Ioo_mem_nhdsGT (by positivity : 0 < c/(C*(1+b^2)))]
    with t hi ht he d hd D hD y hy s hs
  have ha : s^2 ≤ b^2 := by simpa using pow_le_pow_left₀ (abs_nonneg s) hs 2
  have hp := ht.1
  have hl : |t*s| ≤ Real.sqrt t := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs,mul_pow,pow_two t,mul_assoc]
    exact (mul_le_of_le_one_right hp.le
      ((mul_le_mul_of_nonneg_left ha hp.le).trans ((lt_div_iff₀ (by positivity)).mp ht.2).le))
  have h₀ := (hi d hd D hD y hy s hl).2.1
  simp only [covNorm,cov,Finset.univ_unique,Finset.sum_singleton,Real.sqrt_sq_eq_abs,
    iteratedDeriv_zero,logD,Real.exp_zero,mul_one,jetError,zero_add,Finset.sum_range_one,
    pow_zero,one_mul,(H.expansion hd hD).1 y hy s,pow_one] at h₀
  rw [Real.sq_sqrt (by positivity)] at h₀
  refine h₀.trans ((mul_le_mul_of_nonneg_left (add_le_add_right ha _) (by positivity)).trans ?_)
  linarith [(lt_div_iff₀ (by positivity)).mp he.2]

end Sheet

end Corner.Mobile
