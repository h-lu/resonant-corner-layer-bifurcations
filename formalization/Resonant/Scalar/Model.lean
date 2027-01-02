module
public import Resonant.Germ.Orientation
public import Resonant.Quadratic.Scale

@[expose] public noncomputable section
namespace Corner.ScalarModel
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
open Germ Quadratic
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]


/-- Small data, with the scaled forcing and the scalar slope in separate factors. -/
abbrev Core (A : Type) [NormedCommRing A] [NormedAlgebra ℝ A] :=
  (ℝ × ℝ) × Input ℝ A × (A →L[ℝ] ℝ)
abbrev Param (A : Type) [NormedCommRing A] [NormedAlgebra ℝ A] :=
  (Core A × (A × ℝ)) × ℝ
abbrev Arg (A : Type) [NormedCommRing A] [NormedAlgebra ℝ A] := Param A × ℝ

def δ (p : Param A) := p.1.1.1.1
def κ (p : Param A) := p.1.1.1.2
def op (p : Param A) := p.1.1.2.1.1
def vec (p : Param A) := p.1.1.2.1.2
def test (p : Param A) := p.1.1.2.2
def force (p : Param A) := p.1.2.1
def shift (p : Param A) := p.1.2.2

def data (z : Arg A) : Input ℝ A :=
  (δ z.1 ^ 3 • op z.1,z.2 • vec z.1 + δ z.1 ^ 3 • force z.1)
def W (z : Arg A) : A := root (data z)
def Z (z : Arg A) : A := force z.1 - op z.1 (W z ^ 2)
def change (z : Arg A) : A :=
  (2*z.2) • (vec z.1 * Z z) + δ z.1 ^ 3 • Z z ^ 2
def f (z : Arg A) : ℝ := shift z.1 + z.1.2*z.2 + z.2^2 + test z.1 (change z)

omit [CompleteSpace A] in
lemma data_reg : ContDiff ℝ ω (data (A := A)) :=
  let h : ContDiff ℝ ω (fun z : Arg A => δ z.1^3) := contDiff_fst.fst.fst.fst.fst.pow 3
  (h.smul contDiff_fst.fst.fst.snd.fst.fst).prodMk
    ((contDiff_snd.smul contDiff_fst.fst.fst.snd.fst.snd).add (h.smul contDiff_fst.fst.snd.fst))

omit [CompleteSpace A] in
lemma data_zero : data (0:Arg A) = 0 := by simp [data,δ]; exact zero_smul ℝ (op (0:Param A))

lemma W_zero : W (0:Arg A) = 0 := by rw [W,data_zero,root_zero]

lemma W_reg : ContDiffAt ℝ ω (W (A := A)) 0 :=
  ContDiffAt.comp (g := root) 0 (by rw [data_zero]; exact root_local.smooth) data_reg.contDiffAt

lemma Z_reg : ContDiffAt ℝ ω (Z (A := A)) 0 :=
  contDiffAt_fst.fst.snd.fst.sub (contDiffAt_fst.fst.fst.snd.fst.fst.clm_apply (W_reg.pow 2))

lemma change_reg : ContDiffAt ℝ ω (change (A := A)) 0 :=
  ((contDiffAt_const.mul contDiffAt_snd).smul
    (contDiffAt_fst.fst.fst.snd.fst.snd.mul Z_reg)).add
      ((contDiffAt_fst.fst.fst.fst.fst.pow 3).smul (Z_reg.pow 2))

lemma f_reg : ContDiffAt ℝ ω (f (A := A)) 0 :=
  ((contDiffAt_fst.fst.snd.snd.add (contDiffAt_fst.snd.mul contDiffAt_snd)).add
    (contDiffAt_snd.pow 2)).add (contDiffAt_fst.fst.fst.snd.snd.clm_apply change_reg)

lemma f_axis : ∀ᶠ t in 𝓝 (0:ℝ), f (A := A) (0,t) = t^2 :=
  Eventually.of_forall fun t => by simp [f,shift,test]

def form (A : Type) [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A] :
    Morse (f (A := A)) := Classical.choice (morse f_reg f_axis)

lemma W_split : ∀ᶠ z in 𝓝 (0 : Arg A), W z = z.2 • vec z.1 + δ z.1^3 • Z z := by
  have ht : Tendsto (data (A := A)) (𝓝 0) (𝓝 0) := by
    simpa only [data_zero] using data_reg.continuous.tendsto (0:Arg A)
  filter_upwards [ht.eventually Quadratic.solves] with z h
  change W z + (δ z.1^3 • op z.1) (W z ^ 2) = z.2 • vec z.1 + δ z.1^3 • force z.1 at h
  rw [smul_apply] at h
  rw [Z,smul_sub,← add_sub_assoc,← h,add_sub_cancel_right]

end Corner.ScalarModel
