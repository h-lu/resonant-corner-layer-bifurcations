module
public import Resonant.Scalar.Tilt

@[expose] public noncomputable section
namespace Corner.ScalarModel
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
open Corner.Germ Quadratic
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]


def clear (p : Param A) : Param A := ((p.1.1,0),p.2)
def unitValue (p : Param A) := (form A).value p / scale p

omit [CompleteSpace A] in
lemma clear_reg : ContDiff ℝ ω (clear (A := A)) :=
  (contDiff_fst.fst.prodMk contDiff_const).prodMk contDiff_snd

def Principal (g : Param A → ℝ) : Prop :=
  ContDiffAt ℝ ω g 0 ∧ ∃ q : Param A → ℝ, ContDiffAt ℝ ω q 0 ∧ q 0 = -(1/4) ∧
    ∀ᶠ p in 𝓝 (0:Param A), g (clear p) = p.2^2 * q p

theorem principal : Principal (form A).value := by
  obtain ⟨q,hq,h0,he⟩ := tilt_factor (A := A)
  have h : ContDiffAt ℝ ω (fun p : Param A => (p.1.1,p.2)) 0 :=
    contDiffAt_fst.fst.prodMk contDiffAt_snd
  exact ⟨(form A).reg f_reg,fun p => q (p.1.1,p.2),hq.comp (f := fun p : Param A => (p.1.1,p.2)) 0 h,h0,
    h.continuousAt.eventually he⟩

theorem principal_unit : Principal (unitValue (A := A)) := by
  obtain ⟨h, q,hq,h0,he⟩ := principal (A := A)
  have hz := (scale_one (A := A)).trans_ne one_ne_zero
  refine ⟨h.div scale_reg hz,fun p => q p / scale (clear p),
    hq.div (scale_reg.comp (f := clear (A := A)) 0 clear_reg.contDiffAt) hz,?_,?_⟩
  · change q 0 / scale (0:Param A) = _
    rw [scale_one,div_one,h0]
  filter_upwards [he] with p hp
  rw [unitValue,hp,mul_div_assoc]

def depthValue (g : Param A → ℝ) (P : ℝ → Param A) (s : ℝ → ℝ) : ℝ → ℝ :=
  fun t => (s t)^2 * g (P t)

lemma depthValue_unit (P : ℝ → Param A) (s : ℝ → ℝ) :
    depthValue unitValue P s = fun t => depthValue (form A).value P s t / scale (P t) := by
  ext t
  simp only [depthValue,unitValue,mul_div_assoc]
end Corner.ScalarModel
