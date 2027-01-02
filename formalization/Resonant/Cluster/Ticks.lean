module
public import Resonant.Cluster.Patch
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

lemma switch {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : (ι → Y) → Prop} [Law R P] (mode : Bool) (f : ℝ → Y)
    (ht : Tendsto τ R.l (𝓝 0)) (n : ℕ)
    (hf : ∀ {τ : ι → ℝ}, Tendsto τ R.l (𝓝 0) →
      Run R τ P n (fun i t => f (timeH (R.h i) t))) :
    Run R τ P n (fun i t => f (tick mode (R.h i) t)) := by
  cases mode with
  | true => exact hf ht
  | false =>
    have ha := (hf (τ := fun _ => 0) tendsto_const_nhds).val
    simp only [timeH,Real.exp_zero,mul_one] at ha
    exact Run.fixed ha

lemma tick_down (mode : Bool) (ht : Tendsto τ R.l (𝓝 0)) :
    Tendsto (fun i => tick mode (R.h i) (τ i)) R.l (𝓝[>] 0) := by
  cases mode
  · exact R.down
  · exact (move ht).down

lemma tick_near {P : ℝ → Prop} (mode : Bool) (ht : Tendsto τ R.l (𝓝 0))
    (hp : ∀ᶠ h in 𝓝[>] (0:ℝ), P h) :
    ∀ᶠ i in R.l, ∀ᶠ t in 𝓝 (τ i), P (tick mode (R.h i) t) := by
  obtain ⟨ε,hε,hm⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  filter_upwards [(tick_down mode ht).eventually (Ioo_mem_nhdsGT hε)] with i hi
  have hc : Continuous (tick mode (R.h i)) := by
    cases mode
    · exact continuous_const
    · exact (time_smooth _).continuous
  exact (hc.continuousAt.eventually (isOpen_Ioo.eventually_mem hi)).mono fun _ hx => hm hx

lemma log_cost (hc : PolynomialLog c) (R : Regime ι) (j : ℕ) :
    Cost R false (fun i => logD j c (R.h i)) := by
  obtain ⟨b,hb,hg⟩ := hc j
  exact ⟨b,hb,-b,(R.down.eventually hg).mono fun i hi => ⟨norm_nonneg _,hi⟩⟩

lemma log_path (hc : PolynomialLog c)
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ), ContDiffAt ℝ ∞ c h)
    (mode : Bool) (ht : Tendsto τ R.l (𝓝 0)) (n : ℕ) :
    Path R τ false n (fun i t => c (tick mode (R.h i) t)) := by
  apply switch mode c ht n
  intro τ ht
  apply Run.via_levels
  · exact ((move ht).down.eventually hs).mono fun i hi =>
      hi.comp (τ i) (f := timeH (R.h i)) (time_smooth _).contDiffAt
  · intro j _
    simp only [LogBounds.rebase]
    exact from_move ht (log_cost hc (move ht) j)


end Corner.Cluster
