module
public import Resonant.ScaledLine.Density

@[expose] public noncomputable section
namespace Corner.ScaledLine
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n k : ℕ} {v : Normal} {R : Family N} {a b c s r t h : ℝ}
  {i j : Bool} {f g u w : Line} {U V W : ℝ → Line} {K S : Set ℝ}
open Velocity
open ShellPolar ShellRadial RadialGround

lemma dot_meas (N : ℕ) (h : ℝ) (hf : ContinuousOn f band) (hg : ContinuousOn g band) :
    AEStronglyMeasurable (fun s => jac N h s * (pull h f s * pull h g s)) volume := by
  let D : Set ℝ := (fun s => h*s) ⁻¹' spanR
  have hd : MeasurableSet D := measurableSet_Ioo.preimage (measurable_const.mul measurable_id)
  let A := fun s => (1+h*s)^(N-1) * (pull h f s * pull h g s)
  have he : (fun s => jac N h s * (pull h f s * pull h g s)) = D.indicator A := by
    ext s
    by_cases hs : h*s ∈ spanR
    · rw [jac,indicator_of_mem hs,indicator_of_mem (show s ∈ D from hs)]
    rw [jac,indicator_of_notMem hs,indicator_of_notMem (show s ∉ D from hs),zero_mul]
  have hm : MapsTo (fun s => 1+h*s) D band := fun _ hs => inner_band (shifted hs)
  have hc : ContinuousOn (fun s => 1+h*s) D := by fun_prop
  rw [he,aestronglyMeasurable_indicator_iff hd]
  exact ((hc.pow _).mul ((continuousOn_const.mul (hf.comp hc hm)).mul
    (continuousOn_const.mul (hg.comp hc hm)))).aestronglyMeasurable hd

def Follows (U : ℝ → Line) (f : Line) :=
  Tracks true univ (fun h => pull h (U h)) f ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ContinuousOn (U h) band

lemma Follows.pair (hu : Follows U f) (hv : Follows V g) (N : ℕ) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), |dot N (U h) (V h) - ∫ s, f s*g s| ≤ c*h := by
  have hs := (jac_track N).mul (hu.1.mul hv.1)
  obtain ⟨c,hc,he⟩ := hs.int ((hu.2.and hv.2).mono fun h hh => dot_meas N h hh.1 hh.2)
  refine ⟨c,hc,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with h hh hp
  rw [dot_eq N hp]
  simpa only [one_mul] using hh

lemma Follows.square (hu : Follows U f) (N : ℕ) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), dot N (U h) (U h) ≤ c := by
  obtain ⟨c,hc,he⟩ := hu.pair hu N
  refine ⟨|∫ s, f s * f s| + c,by positivity,?_⟩
  filter_upwards [he,RefBuild.small] with h hh hp
  linarith [le_abs_self (∫ s, f s * f s),(abs_le.mp hh).2,
    mul_le_of_le_one_right hc.le hp.2.le]

lemma Follows.multiplier (hu : Follows U f) (hg : Continuous g) (hp : PolynomialGrowth g) :
    Follows (fun h r => g ((r-1)/h) * U h r) (fun s => g s*f s) := by
  constructor
  · refine ((Tracks.poly hg hp univ).mul hu.1).congr ?_
    filter_upwards [self_mem_nhdsWithin] with h hh s _
    rw [pull,pull,add_sub_cancel_left,mul_div_cancel_left₀ _ (ne_of_gt hh),mul_left_comm]
  filter_upwards [hu.2] with h hh
  exact (hg.comp (show Continuous (fun r : ℝ => (r-1)/h) by fun_prop)).continuousOn.mul hh

end Corner.ScaledLine
