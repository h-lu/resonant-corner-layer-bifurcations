module
public import Resonant.ShapeZone.Modulation

@[expose] public noncomputable section
namespace Corner.ShapeZone
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh ShapePair Away Mixed JetPull
open PairResolvent (coercive)
open ShapeCount (Ready)
variable {B : Block v P} {σ τ : Bool} {γ D A : ℝ}
  {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
open ShapeBox (Hub moved shift shift_zero)
variable {y : Hub} {w : ι → Hub} {f : ι → Wave}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : ι → X}
  {F : ι → X → Meridian.H} {g : ι → X → ℝ} {b₀ : Bool}

lemma isometry (T : ι → Meridian.H →ₗᵢ[ℂ] Meridian.H) (hf : Path R u b₀ n F) :
    Path R u b₀ n (fun i x => T i (F i x)) := by
  refine hf.post (fun i => (T i).toContinuousLinearMap.restrictScalars ℝ) ?_
  intro z hz
  exact Cost.of_le hz (Eventually.of_forall fun i => (T i).norm_map (z i) |>.le)

lemma phase_path (hg : Path R u false n g) :
    Path R u false n (fun i x => phase (g i x)) := by
  refine chain (G := fun _ => phase) ?_ hg
  apply Run.of_iterated (Eventually.of_forall fun _ => Orbit.phase_smooth.contDiffAt)
  intro k _
  apply Cost.of_le (Rate.const R zero_le_one)
  filter_upwards with i
  have he : iteratedDeriv k phase = fun z => Complex.I^k * phase z := by
    simpa using Orbit.phase_it 1 k
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,he,norm_mul,norm_pow,Complex.norm_I,
    Orbit.phase_norm,one_pow,one_mul]

lemma frequency_cost (hn : Cost R false (fun i => (N i:ℝ))) (σ : Bool) :
    Cost R false (fun i => frequency (N i) σ) := by
  apply Cost.of_le hn
  filter_upwards with i
  cases σ <;> simp [frequency]

lemma tint_path (hf : ∀ i, rapidWave (f i)) (hn : Cost R false (fun i => (N i:ℝ)))
    (hu : Path R w b₀ n (orbit f)) (ha : Cost R false w) (σ : Bool) :
    Path R w b₀ n (orbit (fun i => tint (N i) σ (f i))) := by
  have hw := (JetPull.identity ha n).clm (ContinuousLinearMap.snd ℝ Plane Orbit.Param)
  have hx := (hw.clm (ContinuousLinearMap.fst ℝ Plane ℝ)).clm (ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine (ContourJets.cmul (phase_path ((Run.fixed (frequency_cost hn σ)).mul hx))
    (isometry (fun i => modulate (N i) σ) hu)).congr ?_
  filter_upwards with i
  filter_upwards with y
  exact modulate_act (hf i) .. 

lemma constant_path {e : Wave} (he : rapidWave e) (R : Regime ι) (n : ℕ) :
    Path R (fun _ => (0:Hub)) false n (orbit (fun _ => e)) :=
  compact (isCompact_singleton (x := (0:Hub)))
    (fun _ _ => (orbit_smooth (ι := Unit) (f := fun _ => e) (fun _ => he) ()).contDiffAt)
    (Eventually.of_forall fun _ => rfl) n

lemma leading_path (hv : Calibrated v) (hn : Cost R false (fun i => (N i:ℝ))) (n : ℕ) :
    Path R (fun _ => (0:Hub)) false n (orbit (fun i => ShapeFrame.seed v (N i))) ∧
    Path R (fun _ => (0:Hub)) false n (orbit (fun i => star (ShapeFrame.seed v (N i)))) := by
  have he := Ripple.ground_ok hv
  have ht := tint_path (fun _ => he) hn (constant_path he R n) (Cost.const R 0)
  simp only [negative]
  exact ⟨ht false,ht true⟩

end Corner.ShapeZone
