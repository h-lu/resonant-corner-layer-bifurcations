module
public import Resonant.ShellFree.Support
public import Resonant.Slow.Input
public import Resonant.Reference.Flat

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

lemma finite (hf : Est K 1 a f) (j : ℕ) (he : b + j ≤ a) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, ‖iteratedFDeriv ℝ j (f h) x‖ ≤ C*h^b := by
  induction j generalizing f a with
  | zero =>
    simpa only [RefBuild.Size,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
      (hf.lower (show b ≤ a by simpa using he)).size
  | succ j ih =>
    have hv (i : Fin N) : Est K 1 (a-1) (actD (some i) f) := hf.act (some i)
    have he' : b + j ≤ a-1 := by push_cast at he; linarith
    choose B hB he using fun i => ih (hv i) he'
    have h0 : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => (hB i).le
    refine ⟨1+∑ i, B i,by positivity,?_⟩
    filter_upwards [eventually_all.mpr he,hf.smooth,small] with h hh hs ht x hx
    refine (Away.full_norm (at_x (hs _ hx)) j).trans ?_
    rw [add_mul,Finset.sum_mul]
    exact (Finset.sum_le_sum fun i _ => hh i x hx).trans
      (le_add_of_nonneg_left (mul_nonneg zero_le_one (Real.rpow_nonneg ht.1.le _)))

lemma close (hf : Est d.closed 1 a f) (hl : (l:ℝ)+1 ≤ a) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Close d l ε (f h) 0 := by
  have ht : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ j : Fin (l+1), ∀ x ∈ d.closed,
      ‖iteratedFDeriv ℝ j.val (f h) x‖ < ε := by
    apply eventually_all.mpr
    intro j
    have hj : (j.val:ℝ) ≤ l := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    obtain ⟨C,hC,hb⟩ := finite hf j.val (show 1 + (j.val:ℝ) ≤ a by linarith)
    filter_upwards [hb,Ioo_mem_nhdsGT (div_pos he hC)] with h hh hn x hx
    apply (hh x hx).trans_lt
    rw [Real.rpow_one]
    exact (lt_div_iff₀' hC).mp hn.2
  filter_upwards [ht] with h hh j hj x hx
  rw [sub_zero]
  exact hh ⟨j,Nat.lt_succ_of_le hj⟩ x hx


lemma small_multiple (hd : Geometry d) (hp : Smooth d.closed p) (l : ℕ) (he : 0 < ε) :
    ∃ a > (0:ℝ), Close d l ε (a • p) 0 := by
  have ht : Est d.closed 1 ((l:ℝ)+1) (fun h => h^(l+1) • p) := by
    have hf := (fixed_est hd.compact hp).loss (show (0:ℝ) ≤ 1 from zero_le_one)
    exact ((pow_est d.closed 1 (l+1)).mul hf).lower (by simp)
  obtain ⟨h,hh,hp⟩ := ((close ht le_rfl he).and eventually_mem_nhdsWithin).exists
  exact ⟨h^(l+1),pow_pos (show 0 < h from hp) _,hh⟩

end Corner.ShellSmall
