module
public import Resonant.NormalGap.Ready

@[expose] public noncomputable section
namespace Corner.NormalGap
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
def Local (d : Data N) (f : Line) := ∀ r ∈ window d, ContDiffAt ℝ 1 f r

lemma Local.cont (hf : Local d f) : ContinuousOn f (window d) :=
  fun _ hr => (hf _ hr).continuousAt.continuousWithinAt

lemma Local.slope (hf : Local d f) : ContinuousOn (deriv f) (window d) :=
  fun _ hr => (((hf _ hr).continuousAt_fderiv one_ne_zero).clm_apply
    (continuousAt_const (y := (1:ℝ)))).continuousWithinAt

def trace (d : Data N) (y : E N) (u : Field N) (r : ℝ) := u (d.atR y r)

lemma ray_mem (hd : Geometry d) (hy : y ∈ d.surface) (hr : r ∈ window d) :
    d.atR y r ∈ d.closed := by
  obtain ⟨T⟩ := collar hd
  exact (RefBuild.at_band hd T hy (abs_le.mpr hr)).1

lemma ray_diff (d : Data N) (y : E N) (r : ℝ) : HasDerivAt (d.atR y) (d.normal y) r := by
  simpa only [Data.atR,one_smul,id_eq] using!
    ((hasDerivAt_id' r).smul_const (d.normal y)).const_add y

lemma trace_local (hd : Geometry d) (hy : y ∈ d.surface) (hu : ClassicalField d u) :
    Local d (trace d y u) := by
  intro r hr
  have hs : ContDiff ℝ 1 (d.atR y) := contDiff_const.add (contDiff_id.smul contDiff_const)
  exact ((hu.1 _ (ray_mem hd hy hr)).of_le (by decide : (1:ℕ∞ω) ≤ 2)).comp
    (f := d.atR y) _ hs.contDiffAt

lemma trace_deriv (hd : Geometry d) (hy : y ∈ d.surface) (hu : ClassicalField d u)
    (hr : r ∈ window d) :
    deriv (trace d y u) r = ⟪gradient u (d.atR y r),d.normal y⟫ := by
  rw [inner_gradient_left]
  exact (((hu.1 _ (ray_mem hd hy hr)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
    r (ray_diff d y r)).deriv

def test (d : Data N) (y : E N) (k f : Line) (r : ℝ) := localized d y k r * f r

lemma test_off (hc : Cut k d.r₀) (hr : r ∉ window d) : test d y k f =ᶠ[𝓝 r] 0 := by
  have hn : r ∉ tsupport k := fun h => hr (Ioo_subset_Icc_self (hc.2.2.2 h))
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with t ht
  simp [test,localized,ht]

lemma test_compact (hc : Cut k d.r₀) : HasCompactSupport (test d y k f) :=
  HasCompactSupport.intro (K := window d) isCompact_Icc fun _ ht => (test_off hc ht).eq_of_nhds

lemma localized_reg (hd : Geometry d) (hy : y ∈ d.surface) (hc : Cut k d.r₀)
    (hr : r ∈ window d) : ContDiffAt ℝ 1 (localized d y k) r :=
  ((hc.2.1.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffAt).mul
    ((half_reg hd hy hr).of_le (by decide))

lemma test_reg (hd : Geometry d) (hy : y ∈ d.surface) (hc : Cut k d.r₀)
    (hf : Local d f) : ContDiff ℝ 1 (test d y k f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t ∈ window d
  · exact (localized_reg hd hy hc ht).mul (hf t ht)
  exact contDiffAt_const.congr_of_eventuallyEq (test_off hc ht)

lemma W_cont (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) (hy : y ∈ d.surface)
    (h : ℝ) : Continuous (fun r => W₀ v d D y (r/h)) := by
  rw [Zoom.W_value hd hl hy]
  have hc : Continuous (if y ∈ D then v.lower else v.upper) := by
    split
    · exact hv.lower.1.continuous
    exact hv.upper.1.continuous
  exact continuous_const.mul (hc.comp (continuous_const.mul (continuous_id.div_const _)))


end Corner.NormalGap
