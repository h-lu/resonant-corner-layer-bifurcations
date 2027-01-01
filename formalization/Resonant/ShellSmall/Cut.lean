module
public import Resonant.ShellSmall.Finite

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

def shrink (χ : Line) (h : ℝ) : Line := fun t => χ (t/h)

lemma cut (hc : Cut χ 1) (hh : 0 < h) (hh' : h < 1/4) : Cut (shrink χ h) (1/4) := by
  have ht : Tendsto (fun t : ℝ => t/h) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).div_const h
  refine ⟨by norm_num,hc.2.1.comp (contDiff_id.div_const _),ht.eventually hc.2.2.1,?_⟩
  refine Subset.trans (b := Icc (-h) h) ?_ (Icc_subset_Ioo (neg_lt_neg hh') hh')
  apply closure_minimal _ isClosed_Icc
  intro t he
  rw [mem_Icc,← abs_le]
  by_contra! hn
  apply he
  apply cut_off hc
  rw [abs_div,abs_of_pos hh,le_div_iff₀ hh,one_mul]
  exact hn.le

def powerCut (χ : Line) (k : ℕ) : Line := fun t => -χ t * t^(k+2)

lemma power_support (hc : Cut χ 1) (k : ℕ) : HasCompactSupport (powerCut χ k) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (-1:ℝ)) (b := 1))
    (isClosed_tsupport _)
  apply closure_minimal _ isClosed_Icc
  intro t ht
  exact Ioo_subset_Icc_self (hc.2.2.2 (subset_tsupport _ (show t ∈ Function.support χ from
    fun hn => ht (by simp [powerCut,hn]))))

lemma scan_est (hN : 2 ≤ N) (hc : Cut χ 1) (k : ℕ) :
    Est (shell N).closed 1 0
      (fun h => sample (shell N).q h (fun _ => powerCut χ k)) := by
  let O := {x : E N | x ≠ 0}
  have ho : IsOpen O := isOpen_ne_fun continuous_id continuous_const
  have hk : (shell N).closed ⊆ O := fun _ hx => closed_ne hx
  have hs : Smooth O (shell N).q :=
    fun _ hx => (contDiffAt_id.norm ℝ hx).sub contDiffAt_const
  have ht : ContDiff ℝ ∞ (powerCut χ k) := hc.2.1.neg.mul (contDiff_id.pow _)
  have hb := Slow.compact_rapid ho ht (power_support hc k)
  simpa using both_scan ho hk (geometry hN).compact hs (hb 0)

end Corner.ShellSmall
