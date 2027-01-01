module
public import Resonant.Cluster.Polynomial
public import Resonant.Mixed.Chain
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter Topology Metric
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 260000
open Quadratic
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
open Away Isolate
variable {ι : Type} {R : Regime ι} {L : ι → Endo W} {Q : ι → Bil W}
    {b : ι → W} {σ : ι → ℝ}
lemma eventually_scaled {z : ι → W} (hz : Cost R false z) :
    ∀ᶠ d : ℝ in atTop, Tendsto (fun i => R.h i ^ d • z i) R.l (𝓝 0) := by
  obtain ⟨c,hc,e,he⟩ := (show Variation.Growth R.l R.h _ from hz)
  filter_upwards [eventually_gt_atTop (-e)] with d hd
  have ht : Tendsto (fun i => c * R.h i ^ (d+e)) R.l (𝓝 0) := by
    simpa only [mul_zero] using (R.rpow (show 0 < d+e by linarith)).const_mul c
  apply squeeze_zero_norm' _ ht
  filter_upwards [he,R.pos] with i hi hp
  rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),Real.rpow_add hp,mul_left_comm c]
  exact mul_le_mul_of_nonneg_left hi.2 (Real.rpow_nonneg hp.le _)

lemma args_limit (hq : Tendsto (fun i => σ i • Q i) R.l (𝓝 0))
    (hl : Cost R true L) (hb : Cost R true b) (hs : Cost R false (fun i => (σ i)⁻¹)) :
    Tendsto (fun i => args (σ i) (L i) (Q i) (b i)) R.l (𝓝 0) :=
  ((flat_zero hl).prodMk_nhds hq).prodMk_nhds (flat_zero (hb.smul hs))

variable [CompleteSpace W]
lemma branch_small (hq : Tendsto (fun i => σ i • Q i) R.l (𝓝 0))
    (hl : Cost R true L) (hb : Cost R true b) (hs : Cost R false (fun i => (σ i)⁻¹)) :
    Cost R true (fun i => branch (args (σ i) (L i) (Q i) (b i))) := by
  let Z : ι → Args W := fun i => ((0,σ i • Q i),0)
  have hz : Tendsto Z R.l (𝓝 0) :=
    (tendsto_const_nhds.prodMk_nhds hq).prodMk_nhds tendsto_const_nhds
  have hx : Cost R true (fun i => args (σ i) (L i) (Q i) (b i) - Z i) := by
    refine ((hl.prod (Cost.zero R true)).prod (hb.smul hs)).congr ?_
    exact Eventually.of_forall fun i => by ext <;> simp [Z,args]
  have hk := Germ.flat_comp branch_prop.smooth (args_limit hq hl hb hs) hz hx
  apply hk.congr
  filter_upwards [hz.eventually branch_prop.left] with i hi
  have he : branch (Z i) = 0 := by simpa [Z,nonlinearTerm] using hi
  rw [he,sub_zero]

lemma answer_eq (hs : ∀ᶠ i in R.l, σ i ≠ 0)
    (ht : Tendsto (fun i => args (σ i) (L i) (Q i) (b i)) R.l (𝓝 0)) :
    ∀ᶠ i in R.l,
      let y := solution (σ i) (L i) (Q i) (b i)
      y = b i + (L i y + Q i y y) :=
  (hs.and (ht.eventually branch_prop.solves)).mono fun _ hi => solves hi.1 hi.2


open Mixed

lemma solution_path {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {τ : ι → Y} {n : ℕ} {L : ι → Y → Endo W} {b : ι → Y → W}
    (hq : Cost R false Q) (hs : Cost R false σ) (hr : Cost R false (fun i => (σ i)⁻¹))
    (hl : Path R τ false n L) (hb : Path R τ false n b)
    (ht : Tendsto (fun i => args (σ i) (L i (τ i)) (Q i) (b i (τ i))) R.l (𝓝 0)) :
    Path R τ false n (fun i x => solution (σ i) (L i x) (Q i) (b i x)) := by
  have hp := (hl.prod (Run.fixed (hq.smul hs))).prod (hb.smul (Run.fixed hr))
  exact (hp.map branch_prop.smooth ht).smul (Run.fixed hs)


end Corner.Cluster
