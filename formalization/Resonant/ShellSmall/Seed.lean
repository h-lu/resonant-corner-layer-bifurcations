module
public import Resonant.ShellSmall.Cut

@[expose] public noncomputable section
namespace Corner.ShellSmall
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell ShellFree NormalODE RefBuild
variable {K : Set (E N)} {C ε : ℝ} {f g : Family N} {η : Line}

lemma estimate (hN : 2 ≤ N) (hc : Cut χ 1) (k : ℕ) (I : ℝ) :
    Est (shell N).closed 1 (↑(k+2:ℕ)) (fun h => seed N k I (shrink χ h)) := by
  let g := fun x : E N => quadrupole x / (I * (k+1:ℕ) * (k+2:ℕ))
  have hg : Smooth (shell N).closed g :=
    fun _ hx => (quad_smooth (closed_ne hx)).div_const _
  have ht := (fixed_est (geometry hN).compact hg).loss zero_le_one
  have hh := ((pow_est (shell N).closed 1 (k+2)).mul (scan_est hN hc k)).mul ht
  rw [add_zero,add_zero] at hh
  apply hh.congr
  apply near_h
  filter_upwards [small] with h h₁
  funext x
  simp only [Pi.mul_apply,fixed,sample,powerCut,seed,shrink,g,shell,div_pow]
  have hp := h₁.1.ne'
  rw [show h^(k+2) * (-χ ((‖x‖-1)/h) * ((‖x‖-1)^(k+2)/h^(k+2))) =
      -χ ((‖x‖-1)/h) * (‖x‖-1)^(k+2) by field_simp]
  ring

lemma choose_cut (hN : 2 ≤ N) (hl : l ≤ k) (he : 0 < ε) (I : ℝ) :
    ∃ χ, Cut χ (1/4) ∧ Close (shell N) l ε (seed N k I χ) 0 := by
  obtain ⟨χ,hc⟩ := cut_exists (show (0:ℝ) < 1 from one_pos)
  have ht : (l:ℝ)+1 ≤ ↑(k+2:ℕ) := by exact_mod_cast (show l+1 ≤ k+2 by omega)
  obtain ⟨h,hh,h₁⟩ := ((close (estimate hN hc k I) ht he).and
    (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4))).exists
  exact ⟨shrink χ h,cut hc h₁.1 h₁.2,hh⟩

end Corner.ShellSmall
