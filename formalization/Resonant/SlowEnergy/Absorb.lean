module
public import Resonant.SlowEnergy.Defect

@[expose] public noncomputable section
namespace Corner.SlowEnergy
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}
open Strip
open Rungs (Ground weight_nn)
open Words (cell comm slope)
variable {I J : Axis} {F G : Strip.Field} {q s D : ℝ} {p : Plane}

def charge (v : Normal) (S : Scale) := 2 + 2*|S.d-v.a|

lemma charge_nn (v : Normal) (S : Scale) : 0 ≤ charge v S := by unfold charge; positivity

lemma absorb (hx : 0 ≤ x) (hd : 0 ≤ D) (hy : 0 ≤ y) (hb : y ≤ D)
    (hq : q^8 ≤ 1/4) (he : x^2 ≤ q^8*(D+(D+x))*x + (S.d-v.a)*y^2) :
    x ≤ charge v S * D := by
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ D + (D+x))) hx
  have h₂ := mul_le_mul (le_abs_self (S.d-v.a)) (pow_le_pow_left₀ hy hb 2)
    (sq_nonneg _) (abs_nonneg _)
  have h₃ : x^2 ≤ (1+2*|S.d-v.a|)*D^2 := by nlinarith only [he,h₁,h₂,sq_nonneg (x-D),sq_nonneg D]
  have h₄ : 1+2*|S.d-v.a| ≤ charge v S^2 := by
    unfold charge
    nlinarith [abs_nonneg (S.d-v.a)]
  apply le_of_sq_le_sq _ (mul_nonneg (charge_nn ..) hd)
  rw [mul_pow]
  exact h₃.trans (mul_le_mul_of_nonneg_right h₄ (sq_nonneg _))

def speed (h : ℝ) := (root h ^ 6)⁻¹

lemma speed_ge (hq : 0 < root h) (hb : root h ≤ 1) : 1 ≤ speed h :=
  (one_le_inv₀ (by positivity : 0 < root h^6)).mpr (pow_le_one₀ hq.le hb)

lemma advance (hg : 0 < ρ) (hq : 0 < q) (hp : q^10 = h)
    (hx : 0 ≤ x) (hd : 0 ≤ D) (hc : 0 ≤ c) (hb : x ≤ c*D)
    (he : (h*ρ*y)^2 ≤ q^8*(D+(D+x))*x) :
    y ≤ (q^6)⁻¹ * ((2+c)/ρ) * D := by
  have hu : h*ρ*y ≤ q^4*((2+c)*D) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (q^4),← pow_mul]
    change _ ≤ q^8*((2+c)*D)^2
    rw [sq ((2+c)*D),← mul_assoc]
    exact he.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (by linarith only [hb]) (by positivity))
      (by linarith only [hb,hd]) hx (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < h*ρ by rw [← hp]; positivity)
  apply hu.trans_eq
  rw [← hp]
  field_simp

end Corner.SlowEnergy
