module
public import Resonant.Branches.Peak
public import Mathlib.Analysis.Calculus.DSlope
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}


open MeasureTheory

lemma segment (hb : |b| < r) (hx : |x| < r) (ht : t ∈ Icc (0:ℝ) 1) :
    |b + t * (x-b)| < r := by
  rw [show b+t*(x-b) = (1-t) • b + t • x by simp [smul_eq_mul]; ring]
  exact abs_lt.mpr ((convex_Ioo (-r) r) (abs_lt.mp hb) (abs_lt.mp hx)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _))

lemma slope_eq (hs : ∀ t : ℝ, |t| ≤ r → ContDiffAt ℝ ∞ f t)
    (hb : |b| < r) (hx : |x| < r) :
    dslope f b x = ∫ t in (0:ℝ)..1, deriv f (b+t*(x-b)) := by
  rcases eq_or_ne x b with rfl|hne
  · simp
  let z (t : ℝ) := b+t*(x-b)
  have hdiff (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : ContDiffAt ℝ ∞ f (z t) :=
    hs _ (segment hb hx (by rwa [uIcc_of_le zero_le_one] at ht)).le
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (f ∘ z) (deriv f (z t) * (x-b)) t := by
    have hz : HasDerivAt z (x-b) t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (x-b)).const_add b
    exact ((hdiff t ht).differentiableAt (by simp)).hasDerivAt.comp _ hz
  have hi : IntervalIntegrable (fun t => deriv f (z t) * (x-b)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have hc : ContinuousAt z t := continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    exact ((((hdiff t ht).derivWithin (m := ∞) (by simp)).continuousAt.comp hc).mul
      continuousAt_const).continuousWithinAt
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [← smul_eq_mul,sub_smul_dslope,mul_comm,← intervalIntegral.integral_mul_const]
  simpa [z] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi).symm

lemma smooth_slope (hs : ∀ t : ℝ, |t| ≤ r → ContDiffAt ℝ ∞ f t)
    (hb : |b| < r) (x : ℝ) (hx : |x| ≤ r) : ContDiffAt ℝ ∞ (dslope f b) x := by
  by_cases he : x = b
  · subst x
    let I := Icc (0:ℝ) 1
    let U := {x : ℝ | |x| < r}
    let w := fun z : ℝ × ℝ => b + z.2*(z.1-b)
    have hu : IsOpen U := isOpen_lt continuous_abs continuous_const
    have hw : ContDiff ℝ ∞ w := contDiff_const.add
      (contDiff_snd.mul (contDiff_fst.sub contDiff_const))
    have hi : Integrable (fun _ : I => (1:ℝ)) volume :=
      (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
        (show IntegrableOn (fun _ : ℝ => (1:ℝ)) I volume from continuous_const.integrableOn_Icc)
    have hg : ContDiffOn ℝ ∞ (deriv f ∘ w) (w ⁻¹' U) :=
      fun z hz => (((hs _ (show |w z| < r from hz).le).derivWithin (m := ∞) (by simp)).comp
        z hw.contDiffAt).contDiffWithinAt
    have hm := TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := ⊤) (U := U)
      hi continuous_subtype_val (hu.preimage hw.continuous) hg
      (fun _ hy t => segment hb hy t.2)
    apply ContDiffOn.contDiffAt (s := U) _ (hu.mem_nhds hb)
    apply hm.congr
    intro y hy
    rw [slope_eq hs hb hy,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
      ← integral_subtype measurableSet_Icc]
    simp only [one_smul,Function.comp_apply,w,I]
  have hd : ContDiffAt ℝ ∞ (fun t => (f t - f b)/(t-b)) x :=
    ((hs _ hx).sub contDiffAt_const).div (contDiffAt_id.sub contDiffAt_const) (sub_ne_zero.mpr he)
  exact hd.congr_of_eventuallyEq ((dslope_eventuallyEq_slope_of_ne f he).mono
    fun _ h => h.trans (slope_def_field _ _ _))

end Corner.Turning
