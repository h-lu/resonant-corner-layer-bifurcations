module
public import Resonant.Directional.Observe

@[expose] public noncomputable section
namespace Corner.Polarization
open Set Filter Topology Equiv
open scoped Classical ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {j k n N : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {f : B → ℝ} {x : B} {A : B [×n]→L[ℝ] ℝ} {c ε : ℝ}

lemma two (hf : ContDiffAt ℝ (↑(n+2)) f x) (z : Fin (n+2) → B) :
    iteratedFDeriv ℝ (n+2) f x z =
      let g := fun y => iteratedFDeriv ℝ n f y (Fin.tail (Fin.tail z))
      fderiv ℝ (fderiv ℝ g) x (z 0) (z (Fin.succ 0)) := by
  have h₁ := hf.differentiableAt_iteratedFDeriv (m := n+1) (by exact_mod_cast Nat.lt_succ_self (n+1))
  rw [h₁.iteratedFDeriv_succ_apply_left']
  have h₂ := (hf.of_le (show (↑(n+1):ℕ∞ω) ≤ ↑(n+2) by exact_mod_cast Nat.le_succ _)).eventually (by simp)
  have he : (fun y => iteratedFDeriv ℝ (n+1) f y (Fin.tail z)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (fun w => iteratedFDeriv ℝ n f w (Fin.tail (Fin.tail z))) y
        (z (Fin.succ 0))) := h₂.mono fun _ h =>
    (h.differentiableAt_iteratedFDeriv (m := n) (by exact_mod_cast Nat.lt_succ_self n)).iteratedFDeriv_succ_apply_left'
  let g := fun y => iteratedFDeriv ℝ n f y (Fin.tail (Fin.tail z))
  have hg : ContDiffAt ℝ 2 g x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => B) ℝ (Fin.tail (Fin.tail z))).contDiff.contDiffAt.comp x
      (hf.iteratedFDeriv_right (i := n) (m := 2) (by simp [add_comm]))
  rw [he.fderiv_eq]
  exact DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ (z (Fin.succ 0))).hasFDerivAt.comp _
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt)).fderiv _

lemma head (hf : ContDiffAt ℝ (↑(n+2)) f x) (z : Fin (n+2) → B) :
    iteratedFDeriv ℝ (n+2) f x (z ∘ swap 0 (Fin.succ 0)) =
      iteratedFDeriv ℝ (n+2) f x z := by
  have ht : Fin.tail (Fin.tail (z ∘ swap 0 (Fin.succ 0))) = Fin.tail (Fin.tail z) := by
    funext i
    change z (swap _ _ i.succ.succ) = _
    rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h))]
    rfl
  let g := fun y => iteratedFDeriv ℝ n f y (Fin.tail (Fin.tail z))
  have hg : ContDiffAt ℝ 2 g x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => B) ℝ (Fin.tail (Fin.tail z))).contDiff.contDiffAt.comp x
      (hf.iteratedFDeriv_right (i := n) (m := 2) (by simp [add_comm]))
  rw [two hf,two hf z,ht]
  simp only [Function.comp_apply,swap_apply_left,swap_apply_right]
  exact hg.isSymmSndFDerivAt (by simp) _ _

end Corner.Polarization
