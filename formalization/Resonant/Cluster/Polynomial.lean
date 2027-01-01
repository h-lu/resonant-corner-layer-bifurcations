module
public import Resonant.Quadratic.Local
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter Topology Metric
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 260000
open Quadratic
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
abbrev Endo (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] := W →L[ℝ] W
abbrev Bil (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] := W →L[ℝ] Endo W
abbrev Args (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] := (Endo W × Bil W) × W

def coeffTerm (x : Args W) := -(x.1.1 + x.1.2 x.2)

def nonlinearTerm (x : Args W) := coeffTerm x x.2

lemma coeff_smooth : ContDiff ℝ ω (coeffTerm : Args W → Endo W) :=
  (contDiff_fst.fst.add (contDiff_fst.snd.clm_apply contDiff_snd)).neg

lemma term_smooth : ContDiff ℝ ω (nonlinearTerm : Args W → W) :=
  coeff_smooth.clm_apply contDiff_snd

lemma apply_deriv_zero {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Z → W →L[ℝ] W} {g : Z → W} (hf : DifferentiableAt ℝ f 0)
    (hg : DifferentiableAt ℝ g 0) (hz : f 0 = 0) (hg' : g 0 = 0) :
    HasFDerivAt (fun x => f x (g x)) (0 : Z →L[ℝ] W) 0 := by
  have ht := HasFDerivAt.clm_apply (𝕜 := ℝ) (E := Z) (H := W) (G := W) (c := f)
    (u := g) hf.hasFDerivAt hg.hasFDerivAt
  rwa [hz,hg',ContinuousLinearMap.zero_comp,map_zero,add_zero] at ht

lemma term_deriv : HasFDerivAt (nonlinearTerm : Args W → W) (0 : Args W →L[ℝ] W) 0 := by
  exact apply_deriv_zero (W := W) (Z := Args W) (f := coeffTerm) (g := Prod.snd)
    (coeff_smooth.differentiable (by simp) _) differentiableAt_snd
    (by simp [coeffTerm]) rfl

variable [CompleteSpace W]
lemma local_term : ∃ g, Local ℝ (nonlinearTerm : Args W → W) g :=
  local_solve term_smooth.contDiffAt (by simp [nonlinearTerm]) term_deriv

def branch (x : Args W) := (local_term (W := W)).choose x
lemma branch_prop : Local ℝ (nonlinearTerm : Args W → W) branch :=
  (local_term (W := W)).choose_spec

def args (s : ℝ) (L : Endo W) (Q : Bil W) (b : W) : Args W :=
  ((L,s • Q),s⁻¹ • b)

def solution (s : ℝ) (L : Endo W) (Q : Bil W) (b : W) := s • branch (args s L Q b)

variable {s : ℝ} {L : Endo W} {Q : Bil W} {b : W}

lemma solves (hs : s ≠ 0)
    (he : branch (args s L Q b) + nonlinearTerm ((args s L Q b).1,branch (args s L Q b)) =
      (args s L Q b).2) :
    let y := solution s L Q b
    y = b + (L y + Q y y) := by
  let y := branch (args s L Q b)
  simp only [nonlinearTerm,coeffTerm,neg_apply,add_apply] at he
  change y + -(L y + (s • Q) y y) = s⁻¹ • b at he
  rw [← sub_eq_add_neg,sub_eq_iff_eq_add] at he
  change s • y = b + (L (s • y) + Q (s • y) (s • y))
  conv_lhs => rw [he]
  rw [smul_add,smul_inv_smul₀ hs,smul_add,map_smul,map_smul,smul_apply,smul_apply,
    map_smul,smul_apply]


end Corner.Cluster
