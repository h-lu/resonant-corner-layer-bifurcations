module
public import Resonant.Scalar.Tilt

@[expose] public noncomputable section
namespace Corner.Dilation
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 380000
open Germ Quadratic ScalarModel
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {p : Param A} {s t : ℝ}

/-- Multiply both forcing coordinates and the spectral slope by the same factor. -/
def shrink (p : Param A) (s : ℝ) : Param A := ((p.1.1,s • p.1.2),s * p.2)

/-- Transfer the dilation to the quadratic operator and remove the additive constant. -/
def transfer (p : Param A) (s : ℝ) : Param A :=
  (((p.1.1.1,(s • op p,vec p),test p),(force p,0)),p.2)

omit [CompleteSpace A] in
lemma shrink_reg : ContDiff ℝ ω (fun z : Param A × ℝ => shrink z.1 z.2) :=
  (contDiff_fst.fst.fst.prodMk (contDiff_snd.smul contDiff_fst.fst.snd)).prodMk
    (contDiff_snd.mul contDiff_fst.snd)

omit [CompleteSpace A] in
lemma transfer_reg : ContDiff ℝ ω (fun z : Param A × ℝ => transfer z.1 z.2) :=
  by
    unfold transfer op vec test force
    fun_prop

omit [CompleteSpace A] in
@[simp] lemma shrink_zero : shrink (0:Param A) 0 = 0 := by simp [shrink]

omit [CompleteSpace A] in
@[simp] lemma transfer_zero : transfer (0:Param A) 0 = 0 := by simp [transfer,op,vec,test,force]; exact zero_smul ℝ (0:A →L[ℝ] A)

omit [CompleteSpace A] in
lemma transfer_loc : Tendsto (fun z : Param A × ℝ => transfer z.1 z.2) (𝓝 0) (𝓝 0) := by
  simpa only [Prod.fst_zero,Prod.snd_zero,transfer_zero] using
    transfer_reg.continuous.tendsto (0 : Param A × ℝ)

omit [CompleteSpace A] in
lemma shrink_loc : Tendsto (fun z : Param A × ℝ => shrink z.1 z.2) (𝓝 0) (𝓝 0) := by
  simpa only [Prod.fst_zero,Prod.snd_zero,shrink_zero] using
    shrink_reg.continuous.tendsto (0 : Param A × ℝ)

abbrev Triple (A : Type) [NormedCommRing A] [NormedAlgebra ℝ A] := (Param A × ℝ) × ℝ

def outer (z : Triple A) : Arg A := (shrink z.1.1 z.1.2,z.1.2 * z.2)
def innerArg (z : Triple A) : Arg A := (transfer z.1.1 z.1.2,z.2)

omit [CompleteSpace A] in
lemma inner_loc : Tendsto (innerArg (A := A)) (𝓝 0) (𝓝 0) :=
  (transfer_loc.comp (continuous_fst.tendsto _)).prodMk_nhds (continuous_snd.tendsto _)

omit [CompleteSpace A] in
lemma outer_loc : Tendsto (outer (A := A)) (𝓝 0) (𝓝 0) := by
  have ht : Tendsto (fun z : Triple A => z.1.2 * z.2) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_fst.snd.mul continuous_snd).tendsto (0:Triple A)
  exact (shrink_loc.comp (continuous_fst.tendsto _)).prodMk_nhds ht


end Corner.Dilation
