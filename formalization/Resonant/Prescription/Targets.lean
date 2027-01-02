module
public import Resonant.Prescription.Knots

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


lemma difference (hw : Schedule r c η δ)
    (hs : ∀ t, |t| ≤ r → ContDiffAt ℝ ∞ m t) :
    (∫ y in (-1:ℝ)..1, deriv m (c*δ+y*width δ η)) * width δ η =
      m (high c η δ) - m (low c η δ) := by
  let z := fun y => c*δ + y*width δ η
  have he (y : ℝ) (hy : y ∈ uIcc (-1:ℝ) 1) : ContDiffAt ℝ ∞ m (z y) :=
    hs _ (hw.inside (by rwa [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hy)).le
  have hd (y : ℝ) (hy : y ∈ uIcc (-1:ℝ) 1) :
      HasDerivAt (m ∘ z) (deriv m (z y) * width δ η) y := by
    have hz : HasDerivAt z (width δ η) y := by
      simpa only [one_mul] using ((hasDerivAt_id' y).mul_const (width δ η)).const_add (c*δ)
    exact ((he y hy).differentiableAt (by simp)).hasDerivAt.comp _ hz
  have hi : IntervalIntegrable (fun y => deriv m (z y) * width δ η) volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    intro y hy
    have hc : ContinuousAt z y := continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    exact ((((he y hy).derivWithin (m := ∞) (by simp)).continuousAt.comp hc).mul
      continuousAt_const).continuousWithinAt
  rw [← intervalIntegral.integral_mul_const]
  simpa [z,high,low,sub_eq_add_neg] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi

lemma ratio (hm : ContDiffAt ℝ ∞ m t) (hs : ContDiffAt ℝ ∞ g t) (hp : 0 < g t)
    (he : m t = b*g t) (hd : deriv m t = b*deriv g t) :
    m t / g t = b ∧ deriv (fun t => m t / g t) t = 0 := by
  refine ⟨(div_eq_iff hp.ne').mpr he,?_⟩
  rw [deriv_fun_div (hm.differentiableAt (by simp)) (hs.differentiableAt (by simp))
    hp.ne',he,hd]
  ring

lemma encode (hw : Schedule r c η δ)
    (hm : ∀ t, |t| ≤ r → ContDiffAt ℝ ∞ m t)
    (hs : ContDiffAt ℝ ∞ g (c*δ)) (hp : 0 < g (c*δ))
    (h₁ : (m (high c η δ)+m (low c η δ))/2 = a^2*δ^2*min η 0*g (c*δ))
    (h₂ : (∫ y in (-1:ℝ)..1, deriv m (c*δ+y*width δ η))/2 =
      a^2*δ^2*min η 0*deriv g (c*δ)) :
    Encoded (fun t => m t/g t) a c η δ := by
  constructor
  · intro he
    apply ratio (hm _ hw.center_lt.le) hs hp
    · rw [min_eq_left he,high,low,width_zero he,add_zero,sub_zero] at h₁
      linarith only [h₁]
    simp [width_zero he,min_eq_left he] at h₂
    linarith only [h₂]
  intro he
  have hd := difference hw hm
  rw [min_eq_right he.le,mul_zero,zero_mul] at h₁ h₂
  have hz : m (high c η δ) - m (low c η δ) = 0 := by
    rw [← hd,show (∫ y in (-1:ℝ)..1, deriv m (c*δ+y*width δ η)) = 0 by
      linarith only [h₂],zero_mul]
  dsimp only
  exact ⟨by rw [show m (low c η δ) = 0 by linarith only [h₁,hz],zero_div],
    by rw [show m (high c η δ) = 0 by linarith only [h₁,hz],zero_div]⟩

end Corner.Prescription
