module
public import Resonant.WaveGram.Unit

@[expose] public noncomputable section
namespace Corner.WaveGram
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open Harmonics Ripple Pencil TransportFlow
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {Z : Peel.Entries} {A : RaySeries.Terms} {e : RaySeries.Shifts} {P : RaySeries.Powers}
  {B D : ℝ → Wave} {Q : Action} {i j n m l : ℕ} {h k C b t a z x : ℝ}
  {f g u w : Wave} {q : Window v M} {X Y : Window v M → Wave}
  {d r : Window v M → ℂ} {I J : Axis} {α β : ℂ}
open Truncated FluxSeries
variable {F G : ℕ → Wave} {U V : ℕ → ℕ → Window v M → ℂ}


lemma rapid (H : Development v M S Z A e) (n : ℕ) (q : Window v M) :
    rapidWave (FluxSeries.wave A n q) :=
  q.mode_rapid H.beta ((amp H.series.amp n).rapid q)

lemma leading (H : Development v M S Z A e) (q : Window v M) :
    rapidWave (q.mode (ground v)) := q.mode_rapid H.beta (ground_ok H.calibrated)

lemma near (H : Development v M S Z A e) (n : ℕ) :
    ∀ᶠ q in Ripple.limit v M,
      waveNorm (FluxSeries.wave A (n+1) q - q.mode (ground v)) ≤ 1/8 := by
  have h := amp (v := v) (M := M) (A := fun i => A (i+1)) (fun i => H.series.amp _) n
  obtain ⟨C,hC,he⟩ := RealShift.value H.calibrated h
  have ht : Tendsto (fun q : Window v M => q.h * (C*Flux.baseSize/Real.sqrt period))
      (Ripple.limit v M) (𝓝 0) := by simpa using
        (Ripple.tends (v := v) (M := M)).mul_const (C*Flux.baseSize/Real.sqrt period)
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with q hq
  have hr := q.mode_rapid H.beta (h.rapid q)
  have hd := Meridian.read (Meridian.mem hr)
  rw [FluxSeries.wave,partialWave,Triangular.tail,H.series.ground,Window.mode,Window.mode,
    add_mul,add_sub_cancel_left,smul_mul_assoc]
  change waveNorm ((q.h:ℂ) • q.mode (partialWave (fun i => A (i+1)) n q)) ≤ _
  rw [Trial.wave_smul hr,Complex.norm_real,Real.norm_of_nonneg q.pos.le,hd.normalized]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ((he q).bound hd)
    (Real.sqrt_nonneg _)) q.pos.le).trans hq

lemma orientation (H : Development v M S Z A e) (n : ℕ) (q : Window v M)
    (hn : waveNorm (FluxSeries.wave A n q - q.mode (ground v)) ≤ 1/8) :
    bracket (q.mode (ground v)) (FluxSeries.wave A n q) =
      (‖bracket (q.mode (ground v)) (FluxSeries.wave A n q)‖:ℂ) := by
  let b := bracket (q.mode (ground v)) (FluxSeries.wave A n q)
  have hg := leading H q
  have hf := rapid H n q
  have hu := mass_one H.calibrated q
  have h₁ := Quartic.norm_bound hg (sub_rapid hf hg)
  rw [Quartic.bracket_sub hg hf hg,hu,Corner.Orientation.unit_norm hg hu,one_mul] at h₁
  have h₂ : |b.re - 1| ≤ 1/8 := by
    simpa [b] using (Complex.abs_re_le_norm _).trans (h₁.trans hn)
  have hp : 0 ≤ b.re := by linarith [abs_le.mp h₂]
  have he : (b.re:ℂ) = b := by
    apply Complex.ext
    · rfl
    exact (overlap H n q).symm
  change b = (‖b‖:ℂ)
  rw [← he,Complex.norm_real,Real.norm_of_nonneg hp]


end Corner.WaveGram
