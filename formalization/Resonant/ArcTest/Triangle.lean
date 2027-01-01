module
public import Resonant.ArcTest.Tip

@[expose] public noncomputable section
namespace Corner.ArcTest
open Set Filter Topology Metric MeasureTheory TopologicalSpace 
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open Meridian (positive)
open AngularCut AngularLimit
variable {d g φ : ℝ → ℂ} {F G : Line}
  {a b c x y z t r s l m p q ε δ C L R T : ℝ} {u : ℂ}

def triangle (ε p q x : ℝ) (u : ℂ) :=
  tip ε x (↑(q-p:ℝ)*u) - tip ε p (↑(q-x:ℝ)*u) - tip ε q (↑(x-p:ℝ)*u)

lemma triangle_smooth (ε p q x : ℝ) (u : ℂ) : ContDiff ℝ ∞ (triangle ε p q x u) :=
  ((smooth_tip ..).sub (smooth_tip ..)).sub (smooth_tip ..)

structure Located (l r ε p q x : ℝ) : Prop where
  low_p : l ≤ p
  low_q : l ≤ q
  low_x : l ≤ x
  p' : p+ε ≤ r
  q' : q+ε ≤ r
  x' : x+ε ≤ r
  pos : 0 < ε

lemma triangle_support (H : Located l r ε p q x) (u : ℂ) :
    ∀ t, t ∉ Icc l r → triangle ε p q x u t = 0 := by
  intro t ht
  simp only [mem_Icc,not_and_or,not_le] at ht
  simp only [triangle,Pi.sub_apply,tip]
  rcases ht with h|h
  · simp [before H.pos (h.le.trans H.low_p),before H.pos (h.le.trans H.low_q),before H.pos (h.le.trans H.low_x)]
  rw [after H.pos (H.x'.trans h.le),after H.pos (H.p'.trans h.le),after H.pos (H.q'.trans h.le)]
  push_cast
  ring

lemma delta (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : |x-y| ≤ b-a := by
  rw [abs_le]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

lemma one_bound (ha : a ≤ l) (hb : r ≤ b) (ht : t ∈ Icc l r)
    {j : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hj : j ∈ Icc l r) :
    ‖tip ε j (↑(x-y:ℝ)*u) t‖ ≤ (b-a)^2 * ‖u‖ := by
  have hi := Icc_subset_Icc ha hb
  have h₁ := delta (hi hx) (hi hy)
  have h₂ := (hinge_bound ε j t).trans (delta (hi ht) (hi hj))
  rw [tip,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_right_comm,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (abs_nonneg _)
    ((abs_nonneg _).trans h₁)) (norm_nonneg _)

lemma triangle_bound (H : Located l r ε p q x) (ha : a ≤ l) (hb : r ≤ b) (t : ℝ) (u : ℂ) :
    ‖triangle ε p q x u t‖ ≤ 3*(b-a)^2 * ‖u‖ := by
  by_cases ht : t ∈ Icc l r
  · have hp : p ∈ Icc l r := ⟨H.low_p,by linarith [H.p',H.pos]⟩
    have hq : q ∈ Icc l r := ⟨H.low_q,by linarith [H.q',H.pos]⟩
    have hx : x ∈ Icc l r := ⟨H.low_x,by linarith [H.x',H.pos]⟩
    simp only [triangle,Pi.sub_apply]
    refine (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans
      (add_le_add (one_bound ha hb ht hq hp hx) (one_bound ha hb ht hq hx hp)))
      (one_bound ha hb ht hx hp hq)).trans_eq ?_)
    ring
  rw [triangle_support H u t ht,norm_zero]
  positivity

end Corner.ArcTest
