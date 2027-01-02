module
public import Resonant.Outside.Interval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public noncomputable section
namespace Corner.Crossing
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Outside
variable {a b c t ε τ H : ℝ} {f g : Line}

def Rising (f : Line) (c ε : ℝ) :=
  LocallyLipschitzOn (Ioo 0 ε) f ∧
  ∀ᵐ t ∂volume.restrict (Ioo 0 ε), |f t| ≤ c → c ≤ t * deriv f t

def clamp (c : ℝ) := clip (-c) c

lemma clamp_lip (c : ℝ) : LipschitzWith 1 (clamp c) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using! clip_lip (-c) c a b

lemma clamp_eq (ht : |t| ≤ c) : clamp c t = t := by
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  rw [clamp,clip,max_eq_left hl,min_eq_left hr]

lemma clamp_low (hc : 0 < c) (ht : t ≤ -c) : clamp c t = -c := by
  rw [clamp,clip,max_eq_right ht,min_eq_left (by linarith)]

lemma clamp_high (ht : c ≤ t) : clamp c t = c := by
  rw [clamp,clip,min_eq_right (le_max_of_le_left ht)]

lemma clamp_deriv (hc : 0 < c) (hf : ContinuousAt f t)
    (ht : |f t| ≤ c → 0 ≤ deriv f t) : 0 ≤ deriv (clamp c ∘ f) t := by
  have hu (s : ℝ) : clamp c (f s) ∈ Icc (-c) c := clip_bound (by linarith) _
  by_cases h : |f t| < c
  · have he : clamp c ∘ f =ᶠ[𝓝 t] f := (hf.abs.eventually (gt_mem_nhds h)).mono
      fun _ hy => clamp_eq (le_of_lt hy)
    rw [he.deriv_eq]
    exact ht h.le
  rcases le_abs.mp (le_of_not_gt h) with hk|hk
  · have hm : IsLocalMax (clamp c ∘ f) t := Eventually.of_forall fun s =>
      (hu s).2.trans_eq (clamp_high hk).symm
    exact hm.deriv_eq_zero.ge
  · have hm : IsLocalMin (clamp c ∘ f) t := Eventually.of_forall fun s =>
      (clamp_low hc (show f t ≤ -c by linarith)).trans_le (hu s).1
    exact hm.deriv_eq_zero.ge

lemma ac_sub (hf : LocallyLipschitzOn (Ioo 0 ε) f) (ha : a ∈ Ioo 0 ε)
    (hb : b ∈ Ioo 0 ε) (hab : a ≤ b) : AbsolutelyContinuousOnInterval f a b := by
  have ht : Icc a b ⊆ Ioo 0 ε := Icc_subset_Ioo ha.1 hb.2
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    isCompact_Icc (hf.mono ht)
  exact LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
    (by rwa [uIcc_of_le hab])

lemma ac_bound (hf : AbsolutelyContinuousOnInterval f a b) (hab : a ≤ b)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), c ≤ deriv f t) :
    (b-a)*c ≤ f b - f a := by
  have h := intervalIntegral.integral_mono_ae_restrict (f := fun _ => c) hab
    intervalIntegrable_const hf.intervalIntegrable_deriv hd
  simpa only [intervalIntegral.integral_const,smul_eq_mul,hf.integral_deriv_eq_sub] using h

lemma Rising.increasing (hf : Rising f c ε) (hc : 0 < c) :
    MonotoneOn (clamp c ∘ f) (Ioo 0 ε) := by
  intro a ha b hb hab
  have he := (clamp_lip c).comp_absolutelyContinuousOnInterval (ac_sub hf.1 ha hb hab)
  have ht : Icc a b ⊆ Ioo 0 ε := Icc_subset_Ioo ha.1 hb.2
  have hr : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ deriv (clamp c ∘ f) t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset ht hf.2,
      ae_restrict_mem measurableSet_Icc] with t h ht'
    have hh := ht ht'
    exact clamp_deriv hc (hf.1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hh)) fun h' =>
      nonneg_of_mul_nonneg_right (hc.le.trans (h h')) hh.1
  exact sub_nonneg.mp (by simpa using ac_bound he hab hr)


lemma Rising.before (hf : Rising f c ε) (hc : 0 < c) (hτ : τ < c)
    (ha : a ∈ Ioo 0 ε) (hb : b ∈ Ioo 0 ε) (hab : a ≤ b)
    (hs : |f b| ≤ τ) : f a ≤ τ := by
  have h := hf.increasing hc ha hb hab
  simp only [Function.comp_apply,clamp_eq (hs.trans hτ.le)] at h
  have ht := h.trans ((le_abs_self _).trans hs)
  unfold clamp clip at ht
  exact (le_max_left _ _).trans ((min_le_iff.mp ht).resolve_right hτ.not_ge)

lemma Rising.between (hf : Rising f c ε) (hc : 0 < c) (hτ : τ < c)
    (ha : a ∈ Ioo 0 ε) (hb : b ∈ Ioo 0 ε) (ht : t ∈ Icc a b)
    (hl : |f a| ≤ τ) (hr : |f b| ≤ τ) : |f t| ≤ τ := by
  have hm := Icc_subset_Ioo ha.1 hb.2 ht
  have h := hf.increasing hc ha hm ht.1
  simp only [Function.comp_apply,clamp_eq (hl.trans hτ.le)] at h
  refine abs_le.mpr ⟨?_,hf.before hc hτ hm hb ht.2 hr⟩
  have hs := (abs_le.mp hl).1.trans h
  exact (le_max_iff.mp (hs.trans (min_le_left _ _))).resolve_right (by linarith)

lemma Rising.width (hf : Rising f c ε) (hc : 0 < c) (hτ : τ < c)
    (hH : 0 < H) (he : 2*H < ε) (ha : a ∈ Icc H (2*H)) (hb : b ∈ Icc H (2*H))
    (hab : a ≤ b) (hl : |f a| ≤ τ) (hr : |f b| ≤ τ) :
    b-a ≤ 4*H*τ/c := by
  have ha' := Icc_subset_Ioo hH he ha
  have hb' := Icc_subset_Ioo hH he hb
  have ht : Icc a b ⊆ Ioo 0 ε := Icc_subset_Ioo ha'.1 hb'.2
  have hd : ∀ᵐ t ∂volume.restrict (Icc a b), c/(2*H) ≤ deriv f t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset ht hf.2,
      ae_restrict_mem measurableSet_Icc] with t h ht'
    have hs := h ((hf.between hc hτ ha' hb' ht' hl hr).trans hτ.le)
    exact (div_le_div_of_nonneg_left hc.le (ht ht').1 (ht'.2.trans hb.2)).trans
      ((div_le_iff₀' (ht ht').1).mpr hs)
  have hh := ac_bound (ac_sub hf.1 ha' hb' hab) hab hd
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hh
  rw [le_div_iff₀ hc]
  nlinarith [(abs_le.mp hl).1,(abs_le.mp hr).2]

def hit (f : Line) (H τ : ℝ) := {t ∈ Icc H (2*H) | |f t| ≤ τ}

lemma Rising.length (hf : Rising f c ε) (hc : 0 < c) (hτ : τ ∈ Ioo 0 c)
    (hH : 0 < H) (he : 2*H < ε) :
    volume.real (hit f H τ) ≤ 8*H*τ/c := by
  have h0 := hτ.1
  rcases (hit f H τ).eq_empty_or_nonempty with h|⟨a,ha⟩
  · rw [h,measureReal_empty]; positivity
  let r := 4*H*τ/c
  have hs : hit f H τ ⊆ Icc (a-r) (a+r) := by
    intro b hb
    rcases le_total a b with h|h
    · have hw := hf.width hc hτ.2 hH he ha.1 hb.1 h ha.2 hb.2
      unfold r; exact ⟨by linarith,by linarith⟩
    have hw := hf.width hc hτ.2 hH he hb.1 ha.1 h hb.2 ha.2
    unfold r; exact ⟨by linarith,by linarith⟩
  refine (measureReal_mono hs (isCompact_Icc.measure_lt_top.ne)).trans ?_
  rw [Real.volume_real_Icc]
  exact max_le (le_of_eq (by unfold r; ring)) (by positivity)

end Corner.Crossing
