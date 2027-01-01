module
public import Resonant.Annulus.Variation
public import Resonant.Away.Directional
public import Resonant.Reference.Sample
@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}

open Physical Away

def evalNorm (i : Fin N) :=
  ‖(ContinuousLinearMap.apply ℝ ℝ (standard i) : (E N →L[ℝ] ℝ) →L[ℝ] ℝ)‖

def cost (N : ℕ) : ℝ := ∑ i : Fin N, evalNorm i ^ 2

lemma cost_nn (N : ℕ) : 0 ≤ cost N := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma lap_jet (hg : ContDiff ℝ ∞ g) (x : E N) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (Lap g) x‖ ≤ cost N * ‖iteratedFDeriv ℝ (k+2) g x‖ := by
  have hd (i : Fin N) : ContDiffAt ℝ ∞ (dir g i) x :=
    Zoom.D_inf hg.contDiffAt _
  have hl (i : Fin N) : ContDiffAt ℝ ∞ (dir (dir g i) i) x :=
    Zoom.D_inf (hd i) _
  have he : Lap g = ∑ i, dir (dir g i) i := by
    funext z
    rw [Finset.sum_apply]
    exact Up.lap_d (hg.contDiffAt.of_le (by simp))
  rw [he,iteratedFDeriv_sum_apply (fun i _ => (hl i).of_le (by simp)),cost,Finset.sum_mul]
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum fun i _ => (dir_norm (hd i) k i).trans ?_
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (dir_norm hg.contDiffAt (k+1) i)
    (norm_nonneg (ContinuousLinearMap.apply ℝ ℝ (standard i) : (E N →L[ℝ] ℝ) →L[ℝ] ℝ))

lemma lap_affine (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    Lap (g + t • f) = Lap g + t • Lap f := by
  funext x
  have h₁ : ContDiffAt ℝ 2 g x := hg.contDiffAt.of_le (by simp)
  have h₂ : ContDiffAt ℝ 2 f x := hf.contDiffAt.of_le (by simp)
  have h₃ : ContDiffAt ℝ 2 (t • f) x := contDiffAt_const.smul h₂
  exact (h₁.laplacian_add h₃).trans (congrArg (Lap g x + ·)
    (InnerProductSpace.laplacian_smul t h₂))

lemma lap_reg (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (Lap g) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    RefBuild.lap_smooth (O := univ) (fun _ _ => hg.contDiffAt) x trivial

lemma log_linear (l : ℕ) (h b : ℝ) : logD l (fun t => t * b) h = h*b := by
  have he : (fun t => h * Real.exp t * b) = fun t => (h*b) * Real.exp t := by
    funext t; ring
  change iteratedDeriv l (fun t => h * Real.exp t * b) 0 = _
  rw [he,iteratedDeriv_const_mul_field,iteratedDeriv_eq_iterate,Real.iter_deriv_exp,
    Real.exp_zero,mul_one]

lemma delta_eq (p : Pulses N) (d : Data N) (i l : ℕ) (h : ℝ) :
    (fun u x => logD l (fun t => deltaTail p d i u t x) h) =
      fun u => h • Lap (tail p u i) := by
  funext u x
  simp only [deltaTail,diff_mean,Pi.smul_apply,smul_eq_mul,log_linear]


end Corner.Annulus
