module
public import Resonant.Shear.Matrix

@[expose] public noncomputable section
namespace Corner.Shear
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point}


def width (p : Plane) := 1 + |p.1|

lemma width_one (p : Plane) : 1 ≤ width p := le_add_of_nonneg_right (abs_nonneg _)
lemma width_pos (p : Plane) : 0 < width p := zero_lt_one.trans_le (width_one p)

lemma large : Tendsto Rlog (𝓝[>] (0:ℝ)) atTop := by
  apply Filter.tendsto_atTop.2
  intro c
  filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-(|c|+1)))]
    with h hh
  rw [Rlog,one_div,Real.log_inv,neg_sq]
  nlinarith only [le_abs_self c,hh,sq_nonneg (Real.log h + 1)]

lemma Poly.global (hu : Poly (fun q => F q.p)) :
    ∃ n : ℕ, ∃ C > 0, ∀ p, |F p| ≤ C * width p ^ n := by
  obtain ⟨n,h⟩ := hu
  obtain ⟨C,hC,hb⟩ := h.exists_pos
  refine ⟨n,C,hC,fun p => ?_⟩
  obtain ⟨t,h₁,h₂⟩ := ((freq.mp hb.bound).and (large.eventually
    (eventually_ge_atTop |p.1|))).exists
  have he := h₁ p (show InBand t p by unfold InBand; linarith only [h₂,abs_nonneg p.1])
  rw [norm_weight] at he
  exact he

lemma log_exp (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Real.exp (-(Rlog h)) ≤ h^k := by
  filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-(k:ℝ))),
    self_mem_nhdsWithin] with h ht hh
  have hp : 0 < h := hh
  rw [← Real.exp_log (pow_pos hp k),Real.log_pow,Real.exp_le_exp,Rlog,one_div,Real.log_inv,neg_sq]
  nlinarith [show Real.log h ≤ 0 from ht.trans (neg_nonpos.mpr (by positivity))]

lemma cutoff_tail (hm : ModelSmooth M) (hf : Decay.Exponential f) (hc : Continuous f)
    (k j : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p : Plane,
      width p ^ j * |(switch M h p.1 - 1)*f p.1| ≤ C * h^k := by
  let P := fun z : ℝ => (1+|z|)^j
  have hP : PolynomialGrowth P := ⟨1,one_pos,j,fun z => by
    simp [P,abs_of_nonneg (show 0 ≤ (1+|z|)^j by positivity)]⟩
  have hp : Continuous P := by unfold P; fun_prop
  obtain ⟨C,hC,he⟩ := (hf.swap hP).bound (hp.mul hc) 1 one_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [log_exp k,Strip.log_pos,self_mem_nhdsWithin] with h hx hr hh p
  obtain ⟨hs,hu,ht⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.1 (p.1/Rlog h)
  have hh' : 0 < h := hh
  by_cases ha : |p.1| ≤ Rlog h
  · rw [switch,ht (by rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]; exact ha),
      sub_self,zero_mul,abs_zero,mul_zero]
    positivity
  have hb : |switch M h p.1 - 1| ≤ 1 := abs_le.mpr (by unfold switch; constructor <;> linarith)
  have h₀ := he p.1
  change |width p ^ j * f p.1| ≤ _ at h₀
  rw [abs_mul,abs_of_pos (pow_pos (width_pos _) _),one_mul] at h₀
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hb)
    (pow_pos (width_pos _) _).le).trans (h₀.trans (mul_le_mul_of_nonneg_left ?_ hC.le))
  exact (Real.exp_le_exp.mpr (neg_le_neg (le_of_not_ge ha))).trans hx


end Corner.Shear
