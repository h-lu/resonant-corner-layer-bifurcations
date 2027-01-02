module
public import Resonant.Branches.Slope
public import Corner.Pulses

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
  {i j n k M : ℕ} {a b c h r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}


structure Curved (f : Line) (r a ε : ℝ) : Prop where
  smooth : ∀ t : ℝ, |t| ≤ r → ContDiffAt ℝ ∞ f t
  bound : ∀ t : ℝ, |t| ≤ r → |iteratedDeriv 2 f t + 2*a^2| ≤ ε

lemma slope_deriv (h : Curved f r a ε) (hb : |b| < r) (hx : |x| ≤ r) (hne : x ≠ b) :
    |deriv (dslope f b) x + a^2| ≤ ε/2 := by
  obtain ⟨z,hz,he⟩ := taylor h.smooth hx hb.le
  have hd := (h.smooth _ hx).differentiableAt (by simp)
  have hs : HasDerivAt (dslope f b)
      ((deriv f x * (x-b) - (f x - f b)) / (x-b)^2) x := by
    have ha := (hd.hasDerivAt.sub_const (f b)).div ((hasDerivAt_id' x).sub_const b)
      (sub_ne_zero.mpr hne)
    rw [mul_one] at ha
    exact ha.congr_of_eventuallyEq ((dslope_eventuallyEq_slope_of_ne f hne).mono
      fun _ h => h.trans (slope_def_field _ _ _))
  have he' : deriv (dslope f b) x = iteratedDeriv 2 f z / 2 := by
    rw [hs.deriv,div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr hne))]
    linear_combination he
  rw [he',show iteratedDeriv 2 f z/2 + a^2 = (iteratedDeriv 2 f z + 2*a^2)/2 by ring,
    abs_div,abs_of_pos (two_pos : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (h.bound z hz) two_pos.le

lemma slope_bound (h : Curved f r a ε) (hb : |b| < r) (hx : |x| ≤ r) :
    |deriv (dslope f b) x + a^2| ≤ ε/2 := by
  by_cases hh : x = b
  · subst x
    have hd := (smooth_slope h.smooth hb b hb.le).derivWithin (m := ∞) (by simp)
    apply le_of_tendsto ((hd.continuousAt.add continuousAt_const).abs.continuousWithinAt
      (s := {b}ᶜ))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuousAt_id.abs.eventually (Iic_mem_nhds hb))] with t ht ht'
    exact slope_deriv h hb ht' ht
  exact slope_deriv h hb hx hh


lemma slope_mean_lt (hs : ∀ t : ℝ, |t| ≤ r → ContDiffAt ℝ ∞ f t)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (he : x < y) :
    ∃ z, |z| ≤ r ∧ deriv f z = (f y - f x)/(y-x) := by
  have hsub := Icc_subset_Icc (abs_le.mp hx).1 (abs_le.mp hy).2
  obtain ⟨z,hz,hv⟩ := exists_deriv_eq_slope f he
    (fun _ ht => (hs _ (abs_le.mpr (hsub ht))).continuousAt.continuousWithinAt)
    (fun _ ht => ((hs _ (abs_le.mpr (hsub (Ioo_subset_Icc_self ht)))).differentiableAt
      (by simp)).differentiableWithinAt)
  exact ⟨z,abs_le.mpr (hsub (Ioo_subset_Icc_self hz)),hv⟩

lemma slope_mean (hs : ∀ t : ℝ, |t| ≤ r → ContDiffAt ℝ ∞ f t)
    (hx : |x| ≤ r) (hy : |y| ≤ r) :
    ∃ z, |z| ≤ r ∧ dslope f x y = deriv f z := by
  rcases lt_trichotomy x y with he|he|he
  · obtain ⟨z,hz,hv⟩ := slope_mean_lt hs hx hy he
    exact ⟨z,hz,by rw [dslope_of_ne _ he.ne',slope_def_field,hv]⟩
  · exact ⟨x,hx,by rw [← he,dslope_same]⟩
  obtain ⟨z,hz,hv⟩ := slope_mean_lt hs hy hx he
  exact ⟨z,hz,by rw [dslope_of_ne _ he.ne,slope_def_field,hv,← neg_div_neg_eq,
    neg_sub,neg_sub]⟩

def divided (f : Line) (x y t : ℝ) := -dslope (dslope f x) y t

lemma divided_bound (h : Curved f r a ε) (hx : |x| < r) (hy : |y| < r) (ht : |t| ≤ r) :
    |divided f x y t - a^2| ≤ ε/2 := by
  obtain ⟨z,hz,he⟩ := slope_mean (smooth_slope h.smooth hx) hy.le ht
  rw [divided,he,← neg_add',abs_neg]
  exact slope_bound h hx hz

lemma divided_eq (hx : f x = 0) (hy : f y = 0) (hd : x = y → deriv f x = 0) (t : ℝ) :
    -(f t) = divided f x y t * ((t-x)*(t-y)) := by
  have hz : dslope f x y = 0 := by
    by_cases hn : y = x
    · rw [hn,dslope_same,hd hn.symm]
    rw [dslope_of_ne _ hn,slope_def_field,hx,hy,sub_self,zero_div]
  rw [divided,neg_mul,mul_comm,mul_assoc,← smul_eq_mul (t-y) (dslope _ _ _),
    sub_smul_dslope,hz,sub_zero,← smul_eq_mul,sub_smul_dslope,hx,sub_zero]

end Corner.Prescription
