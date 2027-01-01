module
public import Resonant.Quadratic.Local

@[expose] public noncomputable section
namespace Corner.Quadratic
open Set Filter Topology Metric
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 250000
variable {𝕜 : Type} [RCLike 𝕜]
variable {A : Type} [NormedCommRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]

abbrev Input (𝕜 A : Type) [RCLike 𝕜] [NormedCommRing A] [NormedAlgebra 𝕜 A] :=
  (A →L[𝕜] A) × A

def square (x : Input 𝕜 A) : A := x.1 (x.2^2)

omit [CompleteSpace A] in
lemma square_reg : ContDiff 𝕜 ω (square : Input 𝕜 A → A) :=
  contDiff_fst.clm_apply (contDiff_snd.pow 2)

omit [CompleteSpace A] in
lemma square_deriv :
    HasFDerivAt (square : Input 𝕜 A → A) (0 : Input 𝕜 A →L[𝕜] A) 0 := by
  have hf : DifferentiableAt 𝕜 (fun x : Input 𝕜 A => x.2^2) 0 :=
    ((contDiffAt_snd (𝕜 := 𝕜) (n := ω)).pow 2).differentiableAt (by simp)
  have ht := (hasFDerivAt_fst (𝕜 := 𝕜) (p := (0:Input 𝕜 A))).clm_apply hf.hasFDerivAt
  simpa only [Prod.fst_zero,Prod.snd_zero,zero_pow (by decide : 2 ≠ 0),map_zero,
    ContinuousLinearMap.zero_comp,add_zero] using! ht

lemma local_square : ∃ g, Local 𝕜 (square : Input 𝕜 A → A) g :=
  local_solve square_reg.contDiffAt (by simp [square]) square_deriv

def root (x : Input 𝕜 A) : A := (local_square (𝕜 := 𝕜) (A := A)).choose x

lemma root_local : Local 𝕜 (square : Input 𝕜 A → A) root :=
  (local_square (𝕜 := 𝕜) (A := A)).choose_spec

lemma root_zero : root (0 : Input 𝕜 A) = 0 := root_local.zero

lemma regular : ∀ᶠ x in 𝓝 (0 : Input 𝕜 A), ContDiffAt 𝕜 ω root x :=
  root_local.smooth.eventually (by simp)

lemma solves : ∀ᶠ x in 𝓝 (0 : Input 𝕜 A), root x + x.1 ((root x)^2) = x.2 :=
  root_local.solves

lemma recovers : ∀ᶠ x in 𝓝 (0 : Input 𝕜 A), root (x.1,x.2 + x.1 (x.2^2)) = x.2 :=
  root_local.left

end Corner.Quadratic
