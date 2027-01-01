module
public import Resonant.PairLocation.Parts

@[expose] public noncomputable section
namespace Corner.PairBranches
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open Away Isolate
variable {ι κ : Type} {R : Regime ι} {S : Regime κ} {f g q : ι → ℝ}
  {v₀ : ι → E k} {b₀ : Bool} {i₀ : κ → ι}
open SlowScale PairRegime
variable {u : ι → Item} {z : Item}
variable {ξ η : E 4} {X Y : ι → E 4} {v : Item}
open PairLocation

lemma sign_iff (h : z.Valid) (b : ℝ) : z.speed*b < 0 ↔ z.t*b < 0 := by
  have ha := h.pos
  unfold Item.speed DilateField.sign
  rcases lt_or_gt_of_ne h.time with ht|ht
  · rw [ite_eq_left ht,mul_neg_iff,mul_neg_iff]
    simp [ht,ha,not_lt_of_ge ht.le,not_lt_of_ge ha.le]
  rw [ite_eq_right (not_lt_of_ge ht.le),mul_neg_iff,mul_neg_iff]
  simp [ht,ha,not_lt_of_ge ht.le,not_lt_of_ge ha.le]

lemma abs_diff (h : z.Valid) (hg : |b| * s^2 = 2*z.a) (x : ℝ) :
    ‖(x^2-s^2)*|b|‖ ≤ ‖2*z.speed+b*x^2‖ := by
  have he := abs_abs_sub_abs_le_abs_sub (b*x^2) (-(2*z.speed))
  rw [abs_mul,abs_of_nonneg (sq_nonneg x),abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),h.speed_abs,
    sub_neg_eq_add,add_comm (b*x^2)] at he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,mul_comm,mul_sub,hg]
  exact he

lemma radial (h : PairRegime.Family R u)
    (he : Cost R true (fun i => 2*(u i).speed + q i * f i ^ 2))
    (hq : Cost R false (fun i => (q i)⁻¹))
    (hp : ∀ᶠ i in R.l, q i ≠ 0 ∧ 0 ≤ f i ∧ 0 ≤ g i ∧ |q i| * g i ^ 2 = 2*(u i).a) :
    (∀ᶠ i in R.l, (u i).t*q i < 0) ∧ Cost R true (fun i => f i - g i) := by
  have h₁ : Cost R false (fun i => |2*(u i).speed|⁻¹) := by
    apply ((Cost.const R (2:ℝ)⁻¹).mul h.ai.cost).congr
    filter_upwards [h.valid] with i hi
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),hi.speed_abs,mul_inv]
  have hs := flat_sign he h₁ (h.valid.mono fun i hi => mul_ne_zero two_ne_zero
    (abs_pos.mp (hi.speed_abs.symm ▸ hi.pos)))
  constructor
  · filter_upwards [hs,h.valid] with i hi hv
    rw [← sign_iff hv]
    by_contra! hu
    exact (not_lt.mpr (show 0 ≤ 2*(u i).speed * (q i * f i ^ 2) by
      rw [show 2*(u i).speed * (q i * f i ^ 2) = 2*((u i).speed*q i)*f i ^ 2 by ring]
      positivity)) hi
  apply small_diff _ (hp.mono fun _ hi => ⟨hi.2.1,hi.2.2.1⟩)
  have hm : Cost R false (fun i => |q i|⁻¹) := by
    simpa only [Real.norm_eq_abs,abs_inv] using Isolate.norm_cost hq
  apply cancel _ hm (hp.mono fun _ hi => (abs_pos.mpr hi.1).ne')
  apply Cost.of_le he
  filter_upwards [h.valid,hp] with i hi hh
  exact abs_diff hi hh.2.2.2 _

end Corner.PairBranches
