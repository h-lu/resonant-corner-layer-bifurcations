module
public import Resonant.GauntCalc.Edge

@[expose] public noncomputable section
namespace Corner.GauntCalc
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}


lemma balance_hi {x y z a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+z+1+a)*(y+z+2)*((y+a)/(y+1)) - (y+z+1+a)*(x+z+2)*((x+a)/(x+1)) =
      (x-y)*(z+1)*(a-1)*(x+y+z+a+2)/((x+1)*(y+1)) := by
  field_simp
  ring

lemma balance_lo {x y z a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (y+z+1+a)*(x+z+2*a)*((y+a)/(y+1)) - (x+z+1+a)*(y+z+2*a)*((x+a)/(x+1)) =
      (x-y)*(z+a)*(a-1)*(x+y+z+2*a+1)/((x+1)*(y+1)) := by
  field_simp
  ring

lemma balance {x y z a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : 0 < a) :
    ((x+y+z+1+2*a)/(x+y+z+1+1+a))*((z+a)/(z+1)) *
      ((x+z+1+a)*(y+z+2)*((y+a)/(y+1)) - (y+z+1+a)*(x+z+2)*((x+a)/(x+1))) =
      (y+z+1+a)*(x+z+2*a)*((y+a)/(y+1)) - (x+z+1+a)*(y+z+2*a)*((x+a)/(x+1)) := by
  rw [balance_hi hx hy,balance_lo hx hy,show x+y+z+a+2=x+y+z+1+1+a by ring,
    show x+y+z+2*a+1=x+y+z+1+2*a by ring]
  field_simp

lemma algebra (r f g u A B C D E F s : ℝ)
    (he : r*u*(B*C*g - A*D*f) = A*F*g - B*E*f) :
    B*(C*(s*r*g*u)+E*(s*f)) = A*(D*(s*r*f*u)+F*(s*g)) := by
  linear_combination s*he



lemma form_rule (hN : 3 ≤ N) (i j k : ℕ) :
    (i+k+1+parameter N)*((j+k+2:ℝ)*closedForm N i (j+1) (k+1) +
        (j+k+2*parameter N)*closedForm N (i+1) j k) =
      (j+k+1+parameter N)*((i+k+2:ℝ)*closedForm N (i+1) j (k+1) +
        (i+k+2*parameter N)*closedForm N i (j+1) k) := by
  have h := algebra _ _ _ _ _ _ _ _ _ _
    (mass N * total N (i+j+k+1) * weight N i * weight N j * weight N k)
    (balance (x := (i:ℝ)) (y := (j:ℝ)) (z := (k:ℝ))
      (by positivity) (by positivity) (by positivity) (param_pos hN))
  unfold closedForm
  rw [show i+(j+1)+(k+1) = i+j+k+1+1 by omega,show i+1+j+(k+1) = i+j+k+1+1 by omega,
    show i+1+j+k = i+j+k+1 by omega,show i+(j+1)+k = i+j+k+1 by omega,
    total.eq_2 N (i+j+k+1),Nat.cast_succ,Nat.cast_add,Nat.cast_add,
    weight.eq_2 N i,weight.eq_2 N j,weight.eq_2 N k]
  convert h using 1 <;> ac_rfl


end Corner.GauntCalc
