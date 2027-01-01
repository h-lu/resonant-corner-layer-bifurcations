module
public import Resonant.Mixed.Fields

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

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {N : ℕ} {B : Base N} {U : Family N} {D : Set (E N)} {v : Normal}
    {u w : ι → Y → X B} {σ : ι → ℝ} {I : ι → ℕ} {L A₀ ε : ℝ}

lemma at_near (hs : SmoothN B.d U) (ht : Tendsto σ R.l (𝓝 0)) :
    ∀ᶠ i in R.l, ∀ᶠ t in 𝓝 (σ i), At B U (timeH (R.h i) t) := by
  obtain ⟨ε,he,hg⟩ := interval B hs
  filter_upwards [(time_down ht).eventually (Ioo_mem_nhdsGT he)] with i hi
  exact ((time_smooth _).continuous.continuousAt.eventually (isOpen_Ioo.eventually_mem hi)).mono
    fun _ hi' => hg _ hi'

lemma field_one (B : Base N) (R : Regime ι) (τ : ι → Y) (n k : ℕ) :
    Fields R τ false n k (fun _ _ => (1 : X B)) :=
  Run.smooth R τ B n k (φ := fun _ => 1) fun _ _ => contDiffAt_const

theorem reference (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
    (ht : Tendsto σ R.l (𝓝 0)) (n k : ℕ) :
    Fields R σ false n k (timeRef B U R) := by
  induction k with
  | zero => exact (time_ref hv hl hu ht n).spatial
  | succ k ih =>
    have hp := Run.smooth R σ B n k B.ok.mean_smooth
    have hq := Run.smooth R σ B n k B.ok.gap_smooth
    have he := flat_error hu.1 hu.2.1 ht n k
    have hh := Run.clock ht n
    have hw := (((ih.smul (hh.pow 3)).add hq.sqField).sub
      (ih.sub hp).sqField).add (he.lower.smul (hh.pow 2))
    apply (hw.gain.smul ((Run.inv_clock ht n).pow 3)).congr
    filter_upwards [at_near hu.1 ht] with i hi
    filter_upwards [hi] with t h
    have ha := reference_eq h.pos h.field (LogBounds.ref_real h) (res_real h)
    simp only [rhs,add_zero] at ha
    rw [inv_pow]
    exact (inv_smul_smul₀ (pow_ne_zero 3 h.pos.ne') _).symm.trans
      (congrArg (fun p => (timeH (R.h i) t ^ 3)⁻¹ • p) ha)

def timePot (B : Base N) (U : Family N) (R : Regime ι) :=
  fun i t => potential B U (timeH (R.h i) t)

theorem potential_jets (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
    (ht : Tendsto σ R.l (𝓝 0)) (n k : ℕ) :
    Fields R σ false n k (timePot B U R) := by
  have hd := (reference hv hl hu ht n k).sub (Run.smooth R σ B n k B.ok.mean_smooth)
  apply (hd.smul ((Run.const R σ n (2:ℝ)).mul ((Run.inv_clock ht n).pow 3))).congr
  filter_upwards [at_near hu.1 ht] with i hi
  filter_upwards [hi] with t h
  have he : h.spectrum.base = LogBounds.ref B U (timeH (R.h i) t) :=
    ContinuousMap.ext fun x => (h.spectrum.base_eq x).symm.trans (LogBounds.ref_real h x)
  rw [timePot,h.potential,pot,he,div_eq_mul_inv,inv_pow]
  rfl

def physZ (B : Base N) (U : Family N) (R : Regime ι) :=
  fun i t => timeH (R.h i) t ^ 2 • timePot B U R i t

theorem coeff_jets (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
    (ht : Tendsto σ R.l (𝓝 0)) (n k : ℕ) :
    Fields R σ false n k (physZ B U R) :=
  (potential_jets hv hl hu ht n k).smul ((Run.clock ht n).pow 2)

lemma coeff_real {i : ι} {t : ℝ} (ha : At B U (timeH (R.h i) t)) :
    Realizes B (Corner.Z B.d U (timeH (R.h i) t)) (physZ B U R i t) := by
  intro x
  rw [physZ,timePot,ContinuousMap.smul_apply,smul_eq_mul,← ha.eval,scalarPot,
    mul_div_cancel₀ _ (pow_ne_zero 2 ha.pos.ne')]
end Corner.Mixed
