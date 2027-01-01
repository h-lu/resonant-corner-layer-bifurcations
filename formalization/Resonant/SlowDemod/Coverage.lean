module
public import Resonant.SlowDemod.Parts

@[expose] public noncomputable section
namespace Corner.SlowDemod
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}
open Strip
open Rungs (Ground weight_nn)
open Words (cell comm slope)
variable {I J : Axis} {F G : Strip.Field} {q s D : ℝ} {p : Plane}
open SlowEnergy (angle size speed root_pos size_nn wave_le vertical)
open SlowEnergy renaming root → tenth
open Orbit
variable {φ : Orbit.Plane → ℂ}
open Away (Regime)
variable {ι : Type} {R : Regime ι} {X Y Z : ι → ℝ} {d e₁ e₂ : ℤ} {U V W : ι → Wave} {N : ι → ℕ}
open SlowSup GroundSlice SmallBand
open GroundBand (margin margin_pos)
open SlowEnergy (Thin price price_nn)
open SlowProject
open Carrier (Radial Circular forcingLine)
variable {F₀ G₀ : Line} {a₀ a₁ : ℝ → ℂ} {D₀ D₁ : ι → ℝ → ℂ} {P Q : ι → Wave}
open SlowSource
open Carrier (Response)
variable {m₀ : ι → ℕ} {p₀ : ℝ} {B₀ : ι → ℝ}
open SlowTrial (degree offset)
open Centers (drift drift_pos energy_eq)
open CubicDecay (Bounded Slow tone osc)
variable {P₀ : PhaseFamily} {A₀ : ι → ℂ}

lemma coefficients (hd : Duo w (star w)) (he : CMode v M h m a e)
    (hw : e = α • w + β • star w) : ‖α‖ ≤ 1 ∧ ‖β‖ ≤ 1 := by
  have h₁ : waveNorm w = 1 := by rw [waveNorm,hd.left_norm,Complex.one_re,Real.sqrt_one]
  have h₂ : waveNorm (star w) = 1 := by rw [CubicDecay.wave_star,h₁]
  have hl := norm_bound hd.fst he.1
  have hr := norm_bound hd.snd he.1
  rw [h₁,Trial.normal he,hw,combine hd.fst hd.fst hd.snd,hd.left_norm,hd.orth,
    mul_one,mul_one,mul_zero,add_zero] at hl
  rw [h₂,Trial.normal he,hw,combine hd.snd hd.fst hd.snd,hd.right_norm,hd.symm,
    mul_one,mul_one,mul_zero,zero_add] at hr
  exact ⟨hl,hr⟩

lemma projection (hp : PairFrame v M L h n m w) (he : CMode v M h m (L h n m σ) e)
    (hu : rapidWave u) :
    ‖bracket e u‖ ≤ ‖osc n (star u) (demodulate n w)‖ + ‖osc n u (demodulate n w)‖ := by
  obtain ⟨α,β,hw⟩ := covering hp he
  have hd := travel hp
  obtain ⟨ha,hb⟩ := coefficients hd he hw
  have hs : bracket u (star w) = conj (bracket (star u) w) := by
    rw [← Packets.bracket_star,star_star]
  rw [osc,osc,CubicDecay.tone_cancel,star_star,← bracket_conj hu he.1,
    RCLike.norm_conj,hw,combine hu hd.fst hd.snd,hs]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ha
  rw [norm_mul,RCLike.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) hb

variable {σ₀ : ι → Bool}
theorem overlap (H : Family v M L ψ c C) (hw : Window R v M L c N m₀)
    (ha : 0 < a) (hn : ∀ᶠ i in R.l, a ≤ R.h i * N i)
    (he : ∀ᶠ i in R.l, CMode v M (R.h i) (m₀ i)
      (L (R.h i) (N i) (m₀ i) (σ₀ i)) (V i))
    (hu : Angular R e₁ U) :
    Away.Cost R true (fun i => bracket (V i) (U i)) := by
  have ht := toAngular (slow H hw)
  have hl := flat hu.conjugate ht ha hn
  have hr := flat hu ht ha hn
  refine Away.Cost.of_le (Away.Rate.add hl hr) ?_
  filter_upwards [frames H hw,he,hu.base.rapid] with i hi hj hk
  exact projection hi hj hk

end Corner.SlowDemod
