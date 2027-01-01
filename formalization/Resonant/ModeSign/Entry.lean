module
public import Resonant.ModeTrial.Joint

@[expose] public noncomputable section
namespace Corner.ModeSign
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ModeTrial (density Moments limitB limitC)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling} {S : Meridian.Scale}
  {a b c r s h t x y z d l ε u w : ℝ} {J₀ : Line}

def entry (l a x t : ℝ) := x^2 / (l+t*a)

lemma ground_or_pos (hv : Calibrated v) {f : Line} (hm : LineMode v.lower l f) :
    l = -v.a ∨ 0 < l := by
  obtain ⟨γ,hγ,_,hg⟩ := hv.laws.2.2.2.2.2.2.2
  exact or_iff_not_imp_left.mpr fun h => hγ.trans_le (hg _ _ hm h)

lemma denominator (ha : 0 < a) (hl : l = -a ∨ 0 < l) (ht : 0 ≤ t) (hn : t ≠ 1) :
    l+t*a ≠ 0 := by
  rcases hl with rfl|hl
  · rw [show -a+t*a = (t-1)*a by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hn) ha.ne'
  exact (add_pos_of_pos_of_nonneg hl (mul_nonneg ht ha.le)).ne'

lemma pair (ha : 0 < a) (hl : l = -a ∨ 0 < l) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hn : t ≠ 1) (hm : u ≠ 1) (he : t+u = 4) (x : ℝ) :
    entry l a x t + entry l a x u = (2*l+4*a)*x^2 / ((l+t*a)*(l+u*a)) := by
  rw [entry,entry,div_add_div _ _ (denominator ha hl ht hn) (denominator ha hl hu hm)]
  congr 1
  linear_combination x^2*a*he

lemma base (ha : 0 < a) (hl : l = -a ∨ 0 < l) (x : ℝ) :
    0 ≤ entry l a x 0 + 3 * entry l a x 4 := by
  rcases hl with rfl|hl
  · unfold entry
    rw [zero_mul,add_zero,show -a+4*a = 3*a by ring]
    exact le_of_eq (by field_simp; ring)
  unfold entry
  positivity

lemma middle (ha : 0 < a) (hl : l = -a ∨ 0 < l) (ht : 1 < t) (hu : 1 < u)
    (he : t+u = 4) (x : ℝ) :
    0 ≤ 2*entry l a x 0 + (entry l a x t + entry l a x u) := by
  have ht' : 0 < t := zero_lt_one.trans ht
  have hu' : 0 < u := zero_lt_one.trans hu
  rcases hl with rfl|hl
  · rw [pair ha (.inl rfl) ht'.le hu'.le ht.ne' hu.ne' he,
      show 2*(-a)+4*a = 2*a by ring,entry,zero_mul,add_zero]
    have hd : 0 < (-a+t*a)*(-a+u*a) :=
      mul_pos (by nlinarith only [ha,ht]) (by nlinarith only [ha,hu])
    have hc : (-a+t*a)*(-a+u*a) ≤ a^2 := by
      rw [show u = 4-t by linarith]
      nlinarith only [sq_nonneg ((t-2)*a)]
    have hk := div_le_div_of_nonneg_left (show 0 ≤ 2*a*x^2 by positivity) hd hc
    exact le_trans (le_of_eq (show 0 = 2*(x^2 / -a) + 2*a*x^2/a^2 by field_simp; ring))
      (add_le_add_right hk _)
  unfold entry
  positivity

lemma outside (ha : 0 < a) (hl : l = -a ∨ 0 < l) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (he : t+u = 4) (hp : t < 1 ∨ u < 1) (x : ℝ) :
    entry l a x t + entry l a x u ≤ entry l a x 0 + entry l a x 4 := by
  have hn : t ≠ 1 := by rcases hp with h|h <;> linarith
  have hm : u ≠ 1 := by rcases hp with h|h <;> linarith
  rw [pair ha hl ht hu hn hm he,pair ha hl (le_refl 0) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num),zero_mul,add_zero]
  have hd : l*(l+4*a) ≤ (l+t*a)*(l+u*a) := by
    have hs := mul_nonneg (mul_nonneg ht hu) (sq_nonneg a)
    linarith only [congrArg (fun y => y*l*a) he,hs]
  rcases hl with rfl|hl
  · have h₁ : (-a+t*a)*(-a+u*a) < 0 := by
      rcases hp with h|h
      · exact mul_neg_of_neg_of_pos (by nlinarith only [ha,h])
          (by nlinarith only [ha,show 1 < u by linarith])
      exact mul_neg_of_pos_of_neg (by nlinarith only [ha,show 1 < t by linarith])
        (by nlinarith only [ha,h])
    have hc := div_le_div_of_nonneg_left
      (mul_nonneg (show 0 ≤ 2*(-a)+4*a by linarith) (sq_nonneg x))
      (neg_pos.mpr h₁) (neg_le_neg hd)
    rwa [div_neg,div_neg,neg_le_neg_iff] at hc
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hd

end Corner.ModeSign
