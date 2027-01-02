module
public import Resonant.WaveGram.Close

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


def mixed (q : Window v M) (f g : Wave) := bracket (star (q.mode f)) (q.mode g)

lemma exchange (hb : Envelope.Smooth (betaZero v M)) (hf : rapidWave f)
    (hg : rapidWave g) (q : Window v M) : mixed q f g = mixed q g f :=
  Corner.Orientation.flipped (q.mode_rapid hb hf) (q.mode_rapid hb hg)

lemma right (hb : Envelope.Smooth (betaZero v M)) (hf : rapidWave f)
    (hg : rapidWave g) (q : Window v M) :
    (q.h:ℂ) * bracket (star (q.mode f)) (dx (q.mode g)) =
      (Complex.I * q.vel) * mixed q f g + q.h * mixed q f (q.slow g) := by
  have h₁ := star_rapid (q.mode_rapid hb hf)
  have h₂ := q.mode_rapid hb hg
  have h₃ := q.mode_rapid hb (q.slow_rapid hb hg)
  have ht : q.mode (q.shift g) =
      (Complex.I*q.vel) • q.mode g + (q.h:ℂ) • q.mode (q.slow g) := by
    rw [Window.shift,Window.mode,add_mul,smul_mul_assoc,smul_mul_assoc]
    rfl
  rw [← Quartic.bracket_mul h₁ (dx_rapid h₂),q.dx_mode hb hg,ht,
    Quartic.bracket_add h₁ (smul_rapid h₂ _) (smul_rapid h₃ _),
    Quartic.bracket_mul h₁ h₂,Quartic.bracket_mul h₁ h₃]
  rfl

lemma parts (hb : Envelope.Smooth (betaZero v M)) (hf : rapidWave f) (hg : rapidWave g)
    (q : Window v M) :
    (2*Complex.I*q.vel) * mixed q f g =
      -(q.h:ℂ) * (mixed q g (q.slow f) + mixed q f (q.slow g)) := by
  have h₁ := q.mode_rapid hb hf
  have h₂ := q.mode_rapid hb hg
  have he := parts_x (star_rapid h₁) h₂
  rw [Flux.dx_star h₁,Corner.Orientation.flipped (dx_rapid h₁) h₂] at he
  have hh := congrArg (fun z : ℂ => (q.h:ℂ)*z) he
  rw [mul_add,mul_zero,right hb hg hf,right hb hf hg,exchange hb hg hf] at hh
  linear_combination hh

lemma step (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M)) (hf : rapidWave f)
    (hg : rapidWave g) (q : Window v M) :
    2*Passage.low v * ‖mixed q f g‖ ≤
      M.ρ*(q.h*(‖mixed q g (q.slow f)‖ + ‖mixed q f (q.slow g)‖)) := by
  have he := congrArg norm (parts hb hf hg q)
  have hp : 0 ≤ q.vel := mul_nonneg q.pos.le (Nat.cast_nonneg _)
  simp only [norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_of_nonneg q.pos.le,Real.norm_of_nonneg hp] at he
  have hu := he.le.trans (mul_le_mul_of_nonneg_left (norm_add_le ..) q.pos.le)
  have h₁ := mul_le_mul_of_nonneg_right q.band.1 (norm_nonneg (mixed q f g))
  rw [show meridianK M q.h q.n = M.ρ*q.vel from q.k_eq] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left hu hm.1.le]


end Corner.WaveGram
