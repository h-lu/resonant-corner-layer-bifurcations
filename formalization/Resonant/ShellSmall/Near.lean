module
public import Resonant.ShellSmall.Seed
public import Resonant.Moments.Result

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

lemma add_close (hp : Smooth d.closed p) (hq : Smooth d.closed q)
    (h : Close d l ε p 0) (h' : Close d l C q 0) : Close d l (ε+C) (p+q) 0 := by
  rw [Close,sub_zero] at h h' ⊢
  intro i hi x hx
  rw [iteratedFDeriv_add_apply ((hp x hx).of_le (by simp)) ((hq x hx).of_le (by simp))]
  exact (norm_add_le ..).trans_lt (add_lt_add (h i hi x hx) (h' i hi x hx))

lemma inside {S : Set (Field N)} (hp : Smooth d.closed p)
    (h : Close d l (ε/2) p 0) (he : 0 < ε)
    (hs : ∀ q, Smooth d.closed q → Close d l ε q 0 → q ∈ S) :
    Corner.Near d p S := by
  refine ⟨l,ε/2,half_pos he,fun q hq hh => hs q hq ?_⟩
  have ht : Smooth d.closed (q-p) := fun _ hx => (hq _ hx).sub (hp _ hx)
  have he' : Close d l (ε/2) (q-p) 0 := by rw [Close,sub_zero]; exact hh
  simpa only [sub_add_cancel,add_halves] using add_close ht hp he' h

theorem data {S : Set (Field N)} (hv : Calibrated v) (hN : 2 ≤ N)
    (hs : Corner.Near (shell N) 0 S) :
    ∃ k I χ a, SeedOK v N k I χ ∧ (0:ℝ) < a ∧
      Corner.Near (shell N) (marked N k I χ a) S := by
  obtain ⟨l,ε,he,hu⟩ := hs
  obtain ⟨k,hk,hev,I,hI⟩ := largeMoments v hv (max (6*N+10) l)
  obtain ⟨χ,hc,hx⟩ := choose_cut hN ((le_max_right _ _).trans hk) (half_pos (half_pos he)) I
  obtain ⟨a,ha,hy⟩ := small_multiple (geometry hN) ShellFree.smooth l (half_pos (half_pos he))
  have hz : Smooth (shell N).closed (a • mark) :=
    fun _ hx => contDiffAt_const.smul (ShellFree.smooth _ hx)
  have ht := add_close (seed_smooth hc.2.1) hz hx hy
  rw [add_halves] at ht
  have hw : SeedOK v N k I χ := ⟨(le_max_left _ _).trans hk,hev,hI,hc⟩
  exact ⟨k,I,χ,a,hw,ha,inside (marked_smooth hw) ht he hu⟩

end Corner.ShellSmall
