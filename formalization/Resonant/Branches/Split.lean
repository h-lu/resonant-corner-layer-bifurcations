module
public import Resonant.Branches.Slope

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}


def positivePart (f : Line) (b x : ℝ) := -dslope (dslope f b) b x

lemma factor (hb : Peak f r b) (hf : f b = 0) (x : ℝ) :
    (x-b)^2 * positivePart f b x = -f x := by
  rw [positivePart,mul_neg,sq,mul_assoc,← smul_eq_mul (x-b) (dslope _ _ _),
    sub_smul_dslope,dslope_same,hb.critical,sub_zero,← smul_eq_mul,sub_smul_dslope,hf,sub_zero]

lemma lower (h : Arc f r d e) (hb : Peak f r b) (hf : f b = 0) (hx : |x| ≤ r) :
    d^2/8 ≤ positivePart f b x := by
  have hne (t : ℝ) (ht : |t| ≤ r) (hn : t ≠ b) : d^2/8 ≤ positivePart f b t := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
    rw [factor hb hf]
    have he := h.drop hb.inside.le ht
    rw [hf,hb.critical,mul_zero,add_zero] at he
    linarith only [he]
  by_cases hp : x = b
  · subst x
    have hs := (smooth_slope (smooth_slope h.smooth hb.inside) hb.inside b hx).neg
    apply ge_of_tendsto (hs.continuousAt.continuousWithinAt (s := {b}ᶜ))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuousAt_id.abs.eventually (Iic_mem_nhds hb.inside))] with t ht ht'
    exact hne _ ht' ht
  exact hne _ hx hp

def signedRoot (f : Line) (b t : ℝ) := (t-b)*Real.sqrt (positivePart f b t)

lemma pos (h : Arc f r d e) (hb : Peak f r b) (hf : f b = 0) (hx : |x| ≤ r) :
    0 < positivePart f b x :=
  lt_of_lt_of_le (div_pos (sq_pos_of_pos h.speed) (by norm_num)) (lower h hb hf hx)

lemma sqrt_reg (h : Arc f r d e) (hb : Peak f r b) (hf : f b = 0) (hx : |x| ≤ r) :
    ContDiffAt ℝ ∞ (fun t => Real.sqrt (positivePart f b t)) x :=
  (smooth_slope (smooth_slope h.smooth hb.inside) hb.inside _ hx).neg.sqrt
    (pos h hb hf hx).ne'

lemma signedRoot_at (h : Arc f r d e) (hb : Peak f r b) (hf : f b = 0) :
    HasDerivAt (signedRoot f b) (Real.sqrt (positivePart f b b)) b := by
  have hg := ((sqrt_reg h hb hf hb.inside.le).differentiableAt (by simp)).hasDerivAt
  simpa only [sub_self,zero_mul,one_mul,add_zero] using!
    (((hasDerivAt_id' b).sub_const b).mul hg)

lemma cross (h : Arc f r d e) (hb : Peak f r b) (hf : f b = 0) :
    ∃ Y Z : Line, (∀ t : ℝ, |t| ≤ r → ContDiffAt ℝ ∞ Y t ∧ ContDiffAt ℝ ∞ Z t ∧
      (∀ X : ℝ, X^2 = -f t ↔ X = Y t ∨ X = Z t)) ∧ Y b = 0 ∧ Z b = 0 ∧
      deriv Y b ≠ deriv Z b := by
  refine ⟨signedRoot f b,-signedRoot f b,fun t ht => ?_,by simp [signedRoot],by simp [signedRoot],?_⟩
  · have hs : ContDiffAt ℝ ∞ (signedRoot f b) t :=
      (contDiffAt_id.sub contDiffAt_const).mul (sqrt_reg h hb hf ht)
    have he : (signedRoot f b t)^2 = -f t := by
      rw [signedRoot,mul_pow,Real.sq_sqrt (pos h hb hf ht).le,factor hb hf]
    refine ⟨hs,hs.neg,fun X => ?_⟩
    rw [← he,sq_eq_sq_iff_eq_or_eq_neg]
    rfl
  have hp := Real.sqrt_pos.mpr (pos h hb hf hb.inside.le)
  rw [(signedRoot_at h hb hf).deriv,(signedRoot_at h hb hf).neg.deriv]
  exact ne_of_gt (by linarith)

end Corner.Turning
