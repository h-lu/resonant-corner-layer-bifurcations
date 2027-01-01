module
public import Resonant.Shear.Integral

@[expose] public noncomputable section
namespace Corner.Shear
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point}


def tail (F : Strip.Field) := mean (slice F)

lemma tail_reg (hf : Band.Smooth F) : Band.Smooth (tail F) := mean_smooth (hf.partial (1,0))

lemma tail_base (F : Strip.Field) (x : ℝ) : tail F (0,x) = slice F (0,x) := by
  simp [tail,mean]

lemma divide (hf : Band.Smooth F) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, F (t,x) = F (0,x) + t*tail F (t,x) := by
  obtain ⟨b,hb,he⟩ := tubes hf
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hb] with t ht x
  have ht' : |t| < b := by simpa [mem_ball,Real.dist_eq] using ht
  have hu (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) : ContDiffAt ℝ ∞ F (s*t,x) :=
    he _ (compressed ht' (by rwa [uIcc_of_le zero_le_one] at hs)) _
  have hd (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun r => F (r*t,x)) (t * slice F (s*t,x)) s := by
    have hk : HasDerivAt (fun r => (r*t,x)) (t • ((1,0):Plane)) s := by
      simpa using! ((hasDerivAt_id' s).mul_const t).prodMk (hasDerivAt_const s x)
    have hh := ((hu s hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hk
    rw [map_smul,smul_eq_mul] at hh
    exact hh
  have hi : IntervalIntegrable (fun s => t * slice F (s*t,x)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    intro s hs
    have he : ContDiffAt ℝ ∞ (slice F) (s*t,x) :=
      ((hu s hs).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact (continuousAt_const.mul (he.continuousAt.comp (f := fun r => (r*t,x))
      ((continuousAt_id.mul continuousAt_const).prodMk continuousAt_const))).continuousWithinAt
  have hx := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_const_mul,zero_mul,one_mul] at hx
  exact sub_eq_iff_eq_add'.mp hx.symm

lemma expansion (hf : Band.Smooth F) :
    ∀ᶠ q in Band.limit, F (Band.loc q) =
      core F q.p.2 + q.h*q.p.1*(core (slice F) q.p.2 + q.h*q.p.1*tail (tail F) (Band.loc q)) := by
  filter_upwards [near.eventually (divide hf),near.eventually (divide (tail_reg hf))]
    with q h₁ h₂
  change F ((Band.loc q).1,q.p.2) = _
  rw [h₁,h₂,tail_base]
  rfl


end Corner.Shear
