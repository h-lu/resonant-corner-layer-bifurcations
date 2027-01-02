module
public import Resonant.SlowDemod.Decay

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

structure Family (v : Normal) (M : Cylinder) (L : Levels) (ψ : Traveling) (c C : ℝ) : Prop where
  cal : Calibrated v
  smooth : ModelSmooth M
  torus : M.toroidal = true
  pos : 0 < c
  cap : 0 < C
  law : ∀ᶠ h in 𝓝[>] (0:ℝ), LevelLaw v M L c C h
  frame : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, NearEnergy v M L c h n m → High h n →
    PairFrame v M L h n m (ψ h n m)
  first : ∀ k, ∃ b > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, NearEnergy v M L c h n m → High h n →
    WaveError (demodulate n (ψ h n m) - Ripple.ground v) k 2 (b*(h/meridianK M h n))

lemma family (hv : Calibrated v) (hm : ModelSmooth M) (ht : M.toroidal = true)
    (hw : Waves v M L ψ) : ∃ c C, Family v M L ψ c C := by
  obtain ⟨c,hc,C,hC,ε,hε,p,_,he,_,_,a,_,ha⟩ := hw.2.2
  have hh : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 ε := Ioo_mem_nhdsGT hε
  refine ⟨c,C,hv,hm,ht,hc,hC,hh.mono (fun _ hi => (he _ hi).1),hh.mono
    (fun _ hi n m hn hk => ((he _ hi).2 _ _ hn hk).1),fun k => ?_⟩
  obtain ⟨b,hb,hg⟩ := ha k 2 0
  refine ⟨b,hb,?_⟩
  filter_upwards [hh,hg] with h hi hj n m hn hk
  have hz := ((he _ hi).2 n m hn hk).2.2.2.1 ht
  have hy : LeadingWave v 0 = Ripple.ground v := by
    funext z x
    simp only [LeadingWave,Pi.zero_apply,Orbit.phase_zero,one_mul]
    rfl
  simpa only [hz,hy,Finset.range_zero,Finset.sum_empty,add_zero,zero_add,pow_one]
    using hj n m hn hk

lemma ratio (hm : ModelSmooth M) (hh : 0 < h) (hn : High h n) :
    h/meridianK M h n ≤ 1/M.ρ := by
  have hp := hm.1
  have he : 0 < (n:ℝ) := (Real.rpow_pos_of_pos hh _).trans_le hn
  have ht : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (show n ≠ 0 from fun ho => by simp [ho] at he)
  rw [meridianK,div_le_div_iff₀ (by positivity) hp,one_mul]
  exact le_mul_of_one_le_right (by positivity) ht

lemma constant (R : Regime ι) (hu : rapidWave u) : UniformDecay R (fun _ => u) := by
  refine ⟨Eventually.of_forall fun _ => hu,fun k => ?_⟩
  obtain ⟨b,hb,he⟩ := hu.2.2 k 2
  exact ⟨b,hb,Eventually.of_forall fun _ => he⟩

end Corner.SlowDemod
