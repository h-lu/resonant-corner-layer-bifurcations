module
public import Resonant.Mixed.Trace
public import Mathlib.Analysis.Calculus.TangentCone.Prod

@[expose] public noncomputable section
namespace Corner.Mixed
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Away
variable {ι Y Z W V : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : Regime ι} {τ : ι → Y} {n m k : ℕ} {b : Bool}
    {f g : ι → Y → Z} {P : (ι → Z) → Prop} {Q : (ι → W) → Prop}


lemma eq_step {s : Set Y} {x : Y} {u v : Y → Z} (hs : UniqueDiffOn ℝ s)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (he : u =ᶠ[𝓝[s] x] v) :
    fderiv ℝ u =ᶠ[𝓝[s] x] fderiv ℝ v := by
  filter_upwards [eventually_mem_nhdsWithin,he,eventually_eventually_nhdsWithin.2 he,
    (nearby hu).filter_mono nhdsWithin_le_nhds,(nearby hv).filter_mono nhdsWithin_le_nhds]
    with y hy ht he' hu' hv'
  rw [← hu'.fderivWithin (hs y hy),← hv'.fderivWithin (hs y hy)]
  exact EventuallyEq.fderivWithin_eq he' ht

lemma Run.congrOn [Law R P] {S : ι → Set Y} (h : Run R τ P n f)
    (hs : ∀ᶠ i in R.l, UniqueDiffOn ℝ (S i) ∧ τ i ∈ S i)
    (hg : ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (g i) (τ i))
    (he : ∀ᶠ i in R.l, g i =ᶠ[𝓝[S i] (τ i)] f i) :
    Run R τ P n g := by
  have hv : P (fun i => g i (τ i)) := Law.congr (R := R) h.val
    ((hs.and he).mono fun _ hi => hi.2.eq_of_nhdsWithin hi.1.2)
  induction n generalizing f g with
  | zero => exact ⟨hg,hv⟩
  | succ n ih =>
    refine ⟨hg,hv,fun v hc => ?_⟩
    have ht := h.next hc
    have hd : ∀ᶠ i in R.l, step g v i =ᶠ[𝓝[S i] τ i] step f v i := by
      filter_upwards [hs,h.reg,hg,he] with i h₁ h₂ h₃ h₄
      exact (eq_step h₁.1 h₃ h₂ h₄).mono fun _ hi => DFunLike.congr_fun hi _
    exact (ih ht (hg.mono fun _ hi =>
        (hi.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const) hd
      (Law.congr (R := R) ht.val
        ((hs.and hd).mono fun _ hi => hi.2.eq_of_nhdsWithin hi.1.2))).test

end Corner.Mixed
