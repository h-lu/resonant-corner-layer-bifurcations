module
public import Resonant.ScaledLine.Pair

@[expose] public noncomputable section
namespace Corner.RadialApprox
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n k : ℕ} {v : Normal} {R : Family N} {a b c s r t h : ℝ}
  {i j : Bool} {f g u w : Line} {U V W : ℝ → Line} {K S : Set ℝ}
open Velocity
open ShellPolar ShellRadial RadialGround
open ShellInvariant ScaledLine
variable {D : Built v (0 : Field N) R} {χ η : Line} {L μ ν δ M : ℝ}

abbrev zone := Icc (-(1/5):ℝ) (1/5)

def trial (v : Normal) (χ : Line) (h r : ℝ) : ℝ :=
  χ (r-1) * v.φ ((r-1)/h) / Real.sqrt h

lemma trial_smooth (hv : Calibrated v) (hc : Cut χ (1/5)) (h : ℝ) :
    ContDiff ℝ ∞ (trial v χ h) := by
  have hu := hv.smooth
  have hh := hc.2.1
  have ht : ContDiff ℝ ∞ (fun r : ℝ => r-1) := contDiff_id.sub contDiff_const
  exact ((hh.comp ht).mul (hu.comp (ht.div_const h))).div_const _

lemma trial_zero (hc : Cut χ (1/5)) (v : Normal) (h : ℝ) (hr : r-1 ∉ zone) :
    trial v χ h =ᶠ[𝓝 r] 0 := by
  have hm : r-1 ∉ tsupport χ := fun ht => hr (Ioo_subset_Icc_self (hc.2.2.2 ht))
  have ht : ContinuousAt (fun t : ℝ => t-1) r := by fun_prop
  filter_upwards [ht.eventually (notMem_tsupport_iff_eventuallyEq.mp hm)] with y hy
  simp [trial,show χ (y-1) = 0 from hy]

lemma trial_profile (hv : Calibrated v) (hc : Cut χ (1/5)) (h : ℝ) :
    Profile (trial v χ h) := by
  refine test_profile (trial_smooth hv hc h) (fun r hr => ?_)
  by_contra hh
  apply (notMem_tsupport_iff_eventuallyEq.mpr (trial_zero hc v h ?_)) hr
  rintro ⟨h₁,h₂⟩
  exact hh ⟨by linarith,by linarith⟩

lemma trial_pull (hh : 0 < h) (v : Normal) (χ : Line) (s : ℝ) :
    pull h (trial v χ h) s = χ (h*s) * v.φ s := by
  rw [pull,trial,add_sub_cancel_left,mul_div_cancel_left₀ _ hh.ne',
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr hh).ne']

lemma slow_track {f : Line} (hf : ContDiff ℝ ∞ f) :
    Tracks false zone (fun h s => f (h*s)) (fun _ => f 0) :=
  Tracks.slow isCompact_Icc (by norm_num [zone]) fun _ _ => hf.contDiffAt.of_le (by simp)

lemma cutoff_track (hc : Cut χ (1/5)) :
    Tracks false zone (fun h s => χ (h*s)) (fun _ => 1) := by
  simpa only [hc.2.2.1.self_of_nhds] using slow_track hc.2.1

lemma follows (hv : Calibrated v) (hc : Cut χ (1/5)) :
    Follows (trial v χ) v.φ := by
  refine ⟨?_,Eventually.of_forall fun h => (trial_profile hv hc h).cont⟩
  have ht : Tracks true zone (fun h s => χ (h*s) * v.φ s) v.φ := by
    simpa only [one_mul,Bool.false_or] using
      (cutoff_track hc).mul (Tracks.exp hv.smooth.continuous hv.tail.value zone)
  refine (ht.extend (a := 1/5) (by norm_num) Ioo_subset_Icc_self ?_).congr ?_
  · refine Eventually.of_forall fun h s hs => ?_
    rw [RefBuild.cut_off hc (le_of_not_ge fun h => hs (abs_le.mp h)),zero_mul]
  filter_upwards [self_mem_nhdsWithin] with h hh s _
  exact trial_pull hh v χ s

lemma trial_mass (hv : Calibrated v) (hc : Cut χ (1/5)) (N : ℕ) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), |dot N (trial v χ h) (trial v χ h) - 1| ≤ c*h := by
  have he := (follows hv hc).pair (follows hv hc) N
  simpa only [← sq,hv.mode.2.2.1] using he

end Corner.RadialApprox
