module
public import Resonant.Branches.Width

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}


variable {N : ℕ} {χ : ScalarChart N} {D : Data N} {H L η : ℝ}

lemma split (h : RootEstimates D H t L e χ) (ht : χ.m t < 0) :
    0 < χ.separation t ∧ (χ.separation t)^2 = -16 * χ.normalized t := by
  let y := Real.sqrt (-χ.m t)
  have hp : 0 < y := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  have hy : y^2 = -χ.m t := Real.sq_sqrt (neg_nonneg.mpr ht.le)
  have ha := (h.1 y hy).2.2 hp.ne'
  have hb := (h.1 (-y) (by rw [neg_sq,hy])).2.2 (neg_ne_zero.mpr hp.ne')
  have hu := pos_of_mul_pos_left ha hp.le
  have hl : χ.μ t (-y) < 0 := neg_of_mul_pos_left hb (neg_nonpos.mpr hp.le)
  exact ⟨sub_pos.mpr (hl.trans hu),(h.2 ht).2⟩

theorem centers (h : Shape χ.m r (deriv χ.b 0) e)
    (hn : Shape χ.normalized r (deriv χ.b 0) e)
    (hη : 4*e ≤ η*(deriv χ.b 0)^2)
    (hr : ∀ t : ℝ, |t| ≤ r → RootEstimates D H t L e χ) :
    Centers χ r η := by
  refine ⟨fun _ hb hm ha => ends h hη hb hm ha,?_⟩
  intro ht
  obtain ⟨b,hb⟩ := hn.peak
  refine ⟨b,hb.inside,fun t he hne => ?_⟩
  have ha := split (hr b hb.inside.le) (ht b hb.inside.le)
  have hc := split (hr t he) (ht t he)
  have hh : (χ.separation b)^2 < (χ.separation t)^2 := by
    rw [ha.2,hc.2]
    exact mul_lt_mul_of_neg_left (hb.strict t he hne) (by norm_num)
  exact lt_of_not_ge fun hu => hh.not_ge (pow_le_pow_left₀ hc.1.le hu 2)
end Corner.Turning
