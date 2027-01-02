module
public import Resonant.Scalar.Model
public import Mathlib.Tactic.Module

@[expose] public noncomputable section
namespace Corner.ScalarModel
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
open Germ Quadratic
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]


variable {d M b x : ℝ} {T : A →L[ℝ] A} {v e : A} {l : A →L[ℝ] ℝ} {z : Arg A}

def base (d M : ℝ) (T : A →L[ℝ] A) (v : A) (l : A →L[ℝ] ℝ) : Core A :=
  ((d,d*M),(d • T,d • v),(d/M) • l)
def forcing (d M : ℝ) (T : A →L[ℝ] A) (e : A) (l : A →L[ℝ] ℝ) : A × ℝ :=
  (-(d^7)⁻¹ • T e,l e / (M*d^10))
def scaled (d M b : ℝ) (T : A →L[ℝ] A) (v e : A) (l : A →L[ℝ] ℝ) : Param A :=
  ((base d M T v l,forcing d M T e l), b / (M*d^5))
def args (d M b : ℝ) (T : A →L[ℝ] A) (v e : A) (l : A →L[ℝ] ℝ) (x : ℝ) : Arg A :=
  (scaled d M b T v e l,x/d^5)

omit [CompleteSpace A] in
lemma data_args (hd : d ≠ 0) :
    data (args d M b T v e l x) = input (d^4) T (x • v - T e) := by
  change (d^3 • (d • T), (x/d^5) • (d • v) + d^3 • (-(d^7)⁻¹ • T e)) =
    (d^4 • T,(d^4)⁻¹ • (x • v - T e))
  rw [smul_smul,← pow_succ,smul_sub,smul_smul,smul_smul,smul_smul,
    show x/d^5*d = (d^4)⁻¹*x by field_simp,
    show d^3 * -(d^7)⁻¹ = -(d^4)⁻¹ by field_simp,neg_smul,sub_eq_add_neg]

lemma answer_args (hd : d ≠ 0) :
    d^4 • W (args d M b T v e l x) = answer (d^4) T (x • v - T e) := by
  rw [W,data_args hd,answer]

lemma W_sq (hz : W z = z.2 • vec z.1 + δ z.1^3 • Z z) :
    W z^2 = z.2^2 • (vec z.1)^2 + δ z.1^3 • change z := by
  rw [hz,add_sq,smul_pow,smul_pow,change,smul_add,← add_assoc,
    mul_assoc (2:A),smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_smul,
    smul_smul,two_mul (δ z.1^3 • _),sq (δ z.1^3)]
  module

lemma wave_sq (hd : d ≠ 0)
    (hz : let w := args d M b T v e l x
          W w = w.2 • vec w.1 + δ w.1^3 • Z w) :
    (answer (d^4) T (x • v - T e))^2 =
      x^2 • v^2 + d^11 • change (args d M b T v e l x) := by
  rw [← answer_args (b := b) (M := M) (l := l) hd,smul_pow,W_sq hz]
  change (d^4)^2 • ((x/d^5)^2 • (d • v)^2 + d^3 • change _) = _
  rw [smul_pow,smul_add,smul_smul,smul_smul,smul_smul,
    show (d^4)^2 * (x/d^5)^2 * d^2 = x^2 by field_simp,
    show (d^4)^2 * d^3 = d^11 by ring]


lemma scaled_scalar (hd : d ≠ 0) (hM : M ≠ 0) (hl : l (v^2) = M)
    (hz : let w := args d M b T v e l x
          W w = w.2 • vec w.1 + δ w.1^3 • Z w) :
    b*x + l (e + (answer (d^4) T (x • v - T e))^2) =
      M*d^10 * f (args d M b T v e l x) := by
  rw [wave_sq hd hz,map_add,map_add,map_smul,map_smul,hl,smul_eq_mul,smul_eq_mul]
  change _ = M*d^10 * (l e / (M*d^10) + b/(M*d^5)*(x/d^5) + (x/d^5)^2 +
    ((d/M) • l) (change (args d M b T v e l x)))
  rw [smul_apply,smul_eq_mul]
  field_simp
  ring

lemma scaled_height (hd : d ≠ 0) (hM : M ≠ 0) (hl : l (v^2) = M)
    (hz : let w := args d M b T v e l x
          W w = w.2 • vec w.1 + δ w.1^3 • Z w) :
    M*(b*x + l (e + (answer (d^4) T (x • v - T e))^2)) =
      (M*d^5)^2 * f (args d M b T v e l x) := by
  rw [scaled_scalar hd hM hl hz]
  ring

end Corner.ScalarModel
