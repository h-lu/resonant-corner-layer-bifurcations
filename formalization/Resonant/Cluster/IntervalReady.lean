module
public import Resonant.Cluster.BoxChart
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
variable {ι : Type} {R : Regime ι} {H Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
variable {mode : Bool} {S₀ : ι → Set ℝ} {T₀ : ι → ℝ → Frame B k} {D₀ : ι → ℝ → MatrixR k}
variable {P₀ : ι → ℝ → System B k} {ζ : ι → ComplexAmp k} {ξ₀ : ι → E k} {σ : ι → ℝ}
variable {L₀ P Q₀ : ℝ} {e₀ : ι → ℝ → Fin k → Field N} {Z₀ : ι → ℝ → ComplexAmp k → E N → ℂ}
    {Y₀ : ι → ChartData B k}

lemma disk_reg (C : Driven R τ P₀ δ d L) :
    ∀ᶠ i in R.l, ∀ ζ, ‖ζ‖ ≤ 4 * R.h i ^ L →
      ContDiffAt ℝ ∞ (waveAt (P₀ i) (R.h i ^ d)) (τ i,ζ) ∧
      ContDiffAt ℝ ∞ (correctAt (P₀ i) (R.h i ^ d)) (τ i,ζ) ∧
      ContDiffAt ℝ ∞ (outputAt (P₀ i) (R.h i ^ d)) (τ i,ζ) := by
  have ha := C.disk_approach
  exact RankOne.over_iff.mp ((ha.wave 0).reg.and
    ((ha.correction 0).reg.and (ha.output 0).reg))

lemma Patch.ready (C : Patch β U R τ S₀ mode δ T₀ D₀) (E : Setting β U c)
    (hε : 0 < ε)
    (G : Driven R τ (stream β U c mode R T₀ D₀) δ d L) :
    ∀ᶠ i in R.l, Ready β U c ε (tick mode (R.h i))
      (stream β U c mode R T₀ D₀ i) (R.h i ^ d) (δ i) (R.h i ^ L) (τ i) := by
  filter_upwards [(tick_down mode C.time).eventually (Ioo_mem_nhdsGT hε),
    C.system_near E,(G.paths.frame 0).reg,(G.paths.block 0).reg,
    G.uniform β,disk_reg G] with i ht hs hf hb hu hg
  exact ⟨ht,⟨_,_,_,_,_,hs.self_of_nhds⟩,hf,hb,hu,fun _ h => (hg _ h).1,
    fun _ h => (hg _ h).2.1,fun _ h => (hg _ h).2.2⟩

lemma tick_smooth (mode : Bool) (h : ℝ) : ContDiff ℝ ∞ (tick mode h) := by
  cases mode
  · exact contDiff_const
  · exact time_smooth _

lemma interval_trace {H : ℝ → System B k} {α : Line} {w : ℝ}
    (hr : Interval B U ε) (hα : ContDiff ℝ ∞ α) (hb : 0 < b)
    (hh : ∀ t, |t| ≤ w → Ready β U c ε α H r a b t) :
    ∃ (e : ℝ → Fin k → Field N) (Z : ℝ → ComplexAmp k → E N → ℂ),
      ∀ t, |t| < w/2 → ∀ᶠ u in 𝓝 t, TraceAt β a (⟨H,r,e,Z⟩ : ChartData B k) u (3*b) := by
  by_cases hw : 0 < w
  · let O : Opens ℝ := ⟨ball 0 w,isOpen_ball⟩
    have ho : ∀ t ∈ O, Ready β U c ε α H r a b t :=
      fun _ ht => hh _ (mem_ball_zero_iff.mp ht).le
    obtain ⟨e,Z,hZ⟩ := trace_on hr hα hb ho (isCompact_closedBall 0 (w/2))
      (closedBall_subset_ball (half_lt_self hw))
    exact ⟨e,Z,fun t ht => (continuous_abs.continuousAt.eventually (gt_mem_nhds ht)).mono
      fun _ hi => hZ _ (mem_closedBall_zero_iff.mpr hi.le)⟩
  exact ⟨0,0,fun t ht => False.elim (hw (by linarith [abs_nonneg t]))⟩


end Corner.Cluster
