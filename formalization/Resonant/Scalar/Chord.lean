module
public import Resonant.Scalar.Branch
public import Resonant.Scalar.Scale
public import Resonant.Germ.Chord

@[expose] public noncomputable section
namespace Corner.ScalarModel
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
open Corner.Germ Quadratic
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]


def secant (z : Arg A) := (expansionOf (form A).inv.analytic.analyticAt).chord z
def rem (z : Arg A) := Z (translate z)

lemma secant_reg : ContDiffAt ℝ ω (secant (A := A)) 0 :=
  (expansionOf (form A).inv.analytic.analyticAt).chord_reg

lemma secant_one : secant (0:Arg A) = 1 :=
  (expansionOf (form A).inv.analytic.analyticAt).chord_one (form A).X_axis

lemma secant_eq : ∀ᶠ z in 𝓝 (0:Arg A), (form A).X z - (form A).X (Corner.Germ.flip z) = 2*z.2*secant z :=
  (expansionOf (form A).inv.analytic.analyticAt).chord_eq

lemma rem_reg : ContDiffAt ℝ ω (rem (A := A)) 0 :=
  ContDiffAt.comp (g := Z) 0 (by rw [translate_zero]; exact Z_reg) translate_reg

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d t C k : ℝ} {v : A} {p : Param A}

def state (d : ℝ) (v : A) (z : Arg A) := (d^5*(form A).X z) • v + d^7 • rem z
def loss (C d k : ℝ) (z : Arg A) := |k * secant z - 1| + k * d^2 * C

lemma rem_bound (L : A →L[ℝ] F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0:Arg A),
      ‖L (rem z - rem (Corner.Germ.flip z))‖ ≤ 2*|z.2| * C := by
  have h : ContDiffAt ℝ ω (fun z : Arg A => L (rem z)) 0 :=
    L.contDiff.contDiffAt.comp 0 rem_reg
  simpa only [map_sub] using chord_bound h

lemma state_eq (d : ℝ) (v : A) (z : Arg A)
    (hd : δ z.1 = d) (hv : vec z.1 = d • v)
    (he : W (translate z) = (form A).X z • vec z.1 + δ z.1^3 • rem z) :
    d^4 • W (translate z) = state d v z := by
  rw [he,hv,hd,state]
  module

lemma state_diff (d : ℝ) (v : A) {z : Arg A}
    (he : (form A).X z - (form A).X (Corner.Germ.flip z) = 2*z.2*secant z) :
    state d v z - state d v (Corner.Germ.flip z) = (d^5*(2*z.2)*secant z) • v +
      d^7 • (rem z - rem (Corner.Germ.flip z)) := by
  rw [state,state,add_sub_add_comm,← sub_smul,← mul_sub,he,← smul_sub,← mul_assoc (d^5)]


lemma state_estimate (L : A →L[ℝ] F) {z : Arg A} {b : ℝ} (hd : 0 < d)
    (ht : 0 ≤ z.2) (hb : 0 ≤ b) (hs : d^5*(2*z.2) = b*k) (hv : ‖L v‖ = 1)
    (he : (form A).X z - (form A).X (Corner.Germ.flip z) = 2*z.2*secant z)
    (hr : ‖L (rem z - rem (Corner.Germ.flip z))‖ ≤ 2*|z.2| * C) :
    |‖L (state d v z - state d v (Corner.Germ.flip z))‖ - b| ≤ b * loss C d k z := by
  have he' : ‖b • L v‖ = b := by rw [norm_smul,hv,mul_one,Real.norm_of_nonneg hb]
  rw [state_diff d v he,hs,map_add,map_smul,map_smul]
  refine (show |‖_‖ - b| ≤ ‖_ - b • L v‖ by
    exact (congrArg (fun r => |‖_‖ - r|) he').symm.le.trans (abs_norm_sub_norm_le _ _)).trans ?_
  rw [add_sub_right_comm,← sub_smul,loss,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,hv,mul_one,show b*k*secant z - b = b*(k*secant z-1) by ring,
      Real.norm_eq_abs,abs_mul,abs_of_nonneg hb]
  rw [norm_smul,Real.norm_of_nonneg (pow_pos hd 7).le]
  rw [abs_of_nonneg ht] at hr
  refine (mul_le_mul_of_nonneg_left hr (pow_pos hd 7).le).trans_eq ?_
  rw [← mul_assoc b,← mul_assoc b,← hs]
  ring

end Corner.ScalarModel
