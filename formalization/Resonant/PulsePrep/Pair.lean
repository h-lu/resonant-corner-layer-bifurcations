module
public import Resonant.PulsePrep.First

@[expose] public noncomputable section
namespace Corner.PulsePrep
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside Annulus FiniteMean Passage Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η χ₁ χ₂ G F : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ} {Y : Set (Field N)}
  {p : Pulses N} {A₀ W : Past N} {T : Collar d} {B K M R δ : ℝ} {i k n j : ℕ}
variable {A : Frame d D ρ} {u : Field N} {P : Coeff N} {α β : ℝ}
open Folds Reduce Locality
variable {B₀ : Base N} {Z₀ : ℝ → Field N} {Ξ : ℕ → Controls → ScalarChart N}
  {p₀ : ℝ} {u₀ w₀ : Controls}

lemma pair_bound (hd : Geometry d) (hf : ContinuousOn f d.closed) (hg : ContinuousOn g d.closed) :
    |Pairing d f g| ≤ norm₂ d f * norm₂ d g := by
  have h₁ := (mem_of_continuous hd hf).coeFn_toLp
  have h₂ := (mem_of_continuous hd hg).coeFn_toLp
  rw [← inner_ae h₁ h₂,norm_value h₁,norm_value h₂]
  exact abs_real_inner_le_norm ..

lemma volume_bound (hd : Geometry d) (hc : 0 ≤ C) (he : SupLE d f C) :
    norm₂ d f ≤ C * Real.sqrt (volume.real d.Ω) := by
  have hm : volume d.Ω < ⊤ := (measure_mono subset_closure).trans_lt hd.compact.measure_lt_top
  have hb : Pairing d f f ≤ C^2 * volume.real d.Ω := by
    refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const hm ?_)
    intro x hx
    rw [Real.norm_eq_abs,← sq,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (he _ (subset_closure hx)) 2
  rw [norm₂]
  exact (Real.sqrt_le_sqrt hb).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc])

lemma variation (B₀ : Base N) (hf : FieldVariation B₀.d B₀.d.closed Z₀ f) :
    HasDerivAt (fun t => sample B₀ (Z₀ t)) (sample B₀ f) 0 := by
  have hx : ∀ᶠ a in 𝓝 (0:ℝ), Realizes B₀ (Z₀ a) (sample B₀ (Z₀ a)) :=
    hf.2.2.1.mono fun _ ha => read_sample B₀ (fun _ hx =>
      (ha _ hx).continuousAt.continuousWithinAt)
  have hy := read_sample B₀ (u := f) (fun _ hx => (hf.1 _ hx).continuousAt.continuousWithinAt)
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [hx,hf.2.1.2 ε hε] with t ht he
  simp only [zero_add,Real.norm_eq_abs]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [ContinuousMap.sub_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,← ht x,
    ← hx.self_of_nhds x,← hy x]
  exact he _ x.2

lemma variation_pair (hd : Geometry d) (hf : FieldVariation d d.closed Z₀ f)
    (hg : ContinuousOn g d.closed) :
    HasDerivAt (fun t => Pairing d (Z₀ t) g) (Pairing d f g) 0 := by
  let : CompactSpace (↥d.closed) := isCompact_iff_compactSpace.mp hd.compact
  let B₀ : Base N := ⟨d,hd⟩
  have he := (pair B₀ (sample B₀ g)).hasFDerivAt.comp_hasDerivAt
    (f := fun t => sample B₀ (Z₀ t)) (F := X B₀) (0:ℝ) (variation B₀ hf)
  have hh : ContinuousOn f d.closed := fun _ hx => (hf.1 _ hx).continuousAt.continuousWithinAt
  rw [Folds.pair_comm (sample B₀ g),pair_rep (read_sample B₀ hh) (read_sample B₀ hg)] at he
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [hf.2.2.1] with t ht
  simp only [Function.comp_apply,Folds.pair_comm (sample B₀ g)]
  exact (pair_rep (read_sample B₀ (u := Z₀ t) (fun _ hx =>
    (ht _ hx).continuousAt.continuousWithinAt)) (read_sample B₀ hg)).symm


end Corner.PulsePrep
