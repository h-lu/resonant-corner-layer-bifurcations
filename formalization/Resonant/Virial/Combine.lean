module
public import Resonant.Virial.SideEnergy
public import Resonant.Virial.Control
public import Resonant.Virial.Balance

@[expose] public noncomputable section
namespace Corner.Virial
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Counting Physical
variable {A K c a t s : ℝ} {u z : E N} {D : Set (E N)} {U : Family N}
    {f g φ : Field N} {W : Coeff N} {v : Normal} {X : E N → E N}
open RefBuild Outside
variable {T : Collar d} {χ : Line} {B : ℝ}

def loss (L P C : ℝ) := 2*(2*L+P+L*(C+1))

lemma combine {e f w L P J b u v d q z : ℝ}
    (hw : 1 ≤ w) (hm : w^2 ≤ 2*J) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hL : 0 < L) (hP : 0 < P) (hC : 0 < C) (hr : 0 < r)
    (hs : b ≤ e - z + L * (r * w) * e)
    (hu : |u| ≤ L * (r*w)) (hv : |v| ≤ P * r * w^2)
    (hd : |d| ≤ (C+1)*w) (hq : q = e + d*f) :
    2*b ≤ 2*e - 2*z + v*f + u*q + loss L P C * r * (J * (e+f)) := by
  have hw' := zero_lt_one.trans_le hw
  have ha : |q| ≤ (C+1)*w*(e+f) := by
    rw [hq]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg he,abs_of_nonneg hf,mul_add]
    exact add_le_add (le_mul_of_one_le_left he (one_le_mul_of_one_le_of_one_le
      (by linarith) hw)) (mul_le_mul_of_nonneg_right hd hf)
  have ht := (neg_le_abs (u*q)).trans ((abs_mul ..).le.trans
    (mul_le_mul hu ha (abs_nonneg _) (by positivity)))
  have hj := mul_le_mul_of_nonneg_right ((neg_le_abs v).trans hv) hf
  have hl := mul_le_mul_of_nonneg_left (mul_le_mul
    (show w ≤ w^2 by nlinarith) (le_add_of_nonneg_right hf : e ≤ e+f) he
      (sq_nonneg w)) (mul_pos hL hr).le
  have hk := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left he : f ≤ e+f)
    (show 0 ≤ P*r*w^2 by positivity)
  have hi := mul_le_mul_of_nonneg_left hm (show 0 ≤ (2*L+P+L*(C+1))*r*(e+f) by positivity)
  unfold loss
  linarith only [hs,ht,hj,hl,hk,hi]

lemma Control.error (p : Control d U c C A h) (hb : Bounds T B) (hg : Mask χ K)
    (hx : x ∈ d.closed) (ha : |a| ≤ 1) (hf : ClassicalField d φ) :
    2 * side T h φ x ≤ speedDensity d U h φ x - balance d U h a φ (stretch T χ (Real.sqrt h)) x +
      loss (lin B K) (pot A B C) C * Real.sqrt h * moment d h φ x := by
  let X := stretch T χ (Real.sqrt h)
  have hs := hb.kinetic p.geom hg (x := x) p.short p.tube φ
  rw [mul_sub] at hs
  have hw : |Z d U h x - a| ≤ (C+1)*weight d h x :=
    (abs_sub ..).trans (by
      rw [add_mul,one_mul]
      exact add_le_add ((le_add_of_nonneg_right (abs_nonneg _)).trans (p.high _ hx))
        (ha.trans (weight_ge p.pos _ _)))
  have hu : 0 < pot A B C := by
    have := hb.pos; have := p.inner; have := p.large
    unfold pot; positivity
  have he : weak d U h a φ φ x = h^2 * ‖gradient φ x‖^2 + (Z d U h x-a) * φ x^2 := by
    rw [weak,real_inner_self_eq_norm_sq]; ring
  have ht := combine (weight_ge p.pos d x) (weight_sq p.pos d x) (by positivity)
    (sq_nonneg (φ x)) (lin_pos hb.pos hg.pos) hu p.large (Real.sqrt_pos.mpr p.pos)
    hs (hb.div p.geom hg hx p.short p.tube) (p.pot_bound hb hg hx) hw he
  rw [speedDensity,moment,balance_eq (stretch_reg T hg (Real.sqrt_pos.mpr p.pos) p.tube)
    (hf.1 _ hx) (p.reg.space hx)]
  exact ht.trans_eq (by ring)

end Corner.Virial
