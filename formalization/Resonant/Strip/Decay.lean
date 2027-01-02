module
public import Resonant.Strip.Support

@[expose] public noncomputable section
namespace Corner.Strip
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale}
variable {F G : Field}


def box (h : ℝ) : Set Plane := Icc (-(2*Rlog h)) (2*Rlog h) ×ˢ Icc 0 period

lemma compact_box (h : ℝ) : IsCompact (box h) := isCompact_Icc.prod isCompact_Icc

lemma in_box (hp : p ∈ box h) : InBand h p := abs_le.mpr hp.1

lemma band_mem (hp : InBand h p) (hx : p.2 ∈ Ico 0 period) : p ∈ box h :=
  ⟨abs_le.mp hp,Ico_subset_Icc_self hx⟩

lemma Periodic.it (hF : Periodic F) (i : ℕ) (z : ℝ) :
    Function.Periodic (fun x => iteratedFDeriv ℝ i F (z,x)) period := by
  have he : (fun r => F (r + (0,period))) = F := by
    funext ⟨s,t⟩
    rw [Prod.mk_add_mk,add_zero]
    exact hF s t
  intro x
  have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F) i (0,period) (z,x)
  rw [he,Prod.mk_add_mk,add_zero] at h
  exact h.symm

lemma Slab.decay (hF : Slab h F) (i j : ℕ) :
    ∃ C > 0, ∀ z x, (1+|z|)^j * ‖iteratedFDeriv ℝ i F (z,x)‖ ≤ C := by
  have hc : Continuous (fun p : Plane => (1+|p.1|)^j * ‖iteratedFDeriv ℝ i F p‖) :=
    ((continuous_const.add continuous_fst.abs).pow _).mul
      (hF.smooth.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨B,hB⟩ := (compact_box h).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|B|+1,by positivity,fun z x => ?_⟩
  by_cases hz : |z| ≤ 2*Rlog h
  · obtain ⟨y,hy,he⟩ := (hF.per.it i z).exists_mem_Ico₀ positive x
    rw [he]
    have hb := hB (z,y) (band_mem hz hy)
    exact ((le_abs_self _).trans hb).trans ((le_abs_self _).trans (by linarith))
  · have he : F =ᶠ[𝓝 (z,x)] (fun _ => 0) :=
      (outside (p := (z,x)) hz).mono hF.off
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
    by_cases hi : i = 0
    · rw [hi,norm_iteratedFDeriv_zero,norm_zero,mul_zero]
      positivity
    · rw [iteratedFDeriv_const_of_ne hi,Pi.zero_apply,norm_zero,mul_zero]
      positivity

def asWave (F : Field) : Wave := fun z x => (F (z,x):ℂ)

lemma Slab.rapid (hF : Slab h F) : rapidWave (asWave F) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp hF.smooth,
    fun z x => congrArg Complex.ofReal (hF.per z x),fun i j => ?_⟩
  obtain ⟨C,hC,hb⟩ := hF.decay i j
  refine ⟨C,hC,fun z x => ?_⟩
  change _ * ‖iteratedFDeriv ℝ i (Complex.ofRealLI ∘ F) (z,x)‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hF.smooth.contDiffAt (by simp)]
  exact hb z x

lemma Slab.bound (hF : Slab h F) : ∃ C > 0, ∀ p, |F p| ≤ C := by
  obtain ⟨C,hC,hb⟩ := hF.decay 0 0
  exact ⟨C,hC,fun p => by simpa using hb p.1 p.2⟩


end Corner.Strip
