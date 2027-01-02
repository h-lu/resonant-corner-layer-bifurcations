module
public import Resonant.WaveGram.Oscillation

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


lemma bounded (hx : FiniteWaves X) :
    ∃ C > 0, ∀ q : Window v M, waveNorm (q.mode (X q)) ≤ C := by
  obtain ⟨C,hC,h⟩ := hx.bound 2
  have hp := Meridian.positive
  have hb := Flux.base_pos
  refine ⟨C * Flux.baseSize / Real.sqrt period,by positivity,fun q => ?_⟩
  have he := Meridian.read (Meridian.mem (hx.rapid q))
  rw [waveNorm,mode_bracket,← waveNorm,he.normalized]
  exact div_le_div_of_nonneg_right ((show Flux.Major (X q) C from h q).bound he)
    (Real.sqrt_nonneg _)

theorem oscillatory (hv : Calibrated v) (hm : ModelSmooth M)
    (hb : Envelope.Smooth (betaZero v M)) (hx : FiniteWaves X) (hy : FiniteWaves Y) (n : ℕ) :
    ∃ C > 0, ∀ q : Window v M, ‖mixed q (X q) (Y q)‖ ≤ C*q.h^n := by
  induction n generalizing X Y with
  | zero =>
    obtain ⟨A,hA,h₁⟩ := bounded hx
    obtain ⟨B,hB,h₂⟩ := bounded hy
    refine ⟨A*B,by positivity,fun q => ?_⟩
    have ht := Quartic.norm_bound (star_rapid (q.mode_rapid hb (hx.rapid q)))
      (q.mode_rapid hb (hy.rapid q))
    rw [Packets.waveNorm_star] at ht
    rw [pow_zero,mul_one]
    exact ht.trans (mul_le_mul (h₁ q) (h₂ q) (Quartic.wave_nonneg _) hA.le)
  | succ n ih =>
    obtain ⟨A,hA,h₁⟩ := ih hy (slowed hv hm hb hx)
    obtain ⟨B,hB,h₂⟩ := ih hx (slowed hv hm hb hy)
    have hl := Passage.pos_low hv.2.2.2.2.1
    have hr := hm.1
    refine ⟨M.ρ*(A+B)/(2*Passage.low v),by positivity,fun q => ?_⟩
    apply le_of_mul_le_mul_left _ (show 0 < 2*Passage.low v by positivity)
    refine (step hm hb (hx.rapid q) (hy.rapid q) q).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (h₁ q) (h₂ q)) q.pos.le) hr.le).trans_eq ?_
    rw [pow_succ]
    field_simp

lemma cross (H : Development v M S Z A e) (m n : ℕ) :
    ∃ C > 0, ∀ q : Window v M,
      ‖bracket (star (FluxSeries.wave A m q)) (FluxSeries.wave A m q)‖ ≤ C*q.h^n := by
  have h := (amp (v := v) (M := M) H.series.amp m).finite H.calibrated
  exact oscillatory H.calibrated H.model H.beta h h n


end Corner.WaveGram
