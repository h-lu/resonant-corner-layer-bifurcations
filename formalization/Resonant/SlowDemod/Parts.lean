module
public import Resonant.SlowDemod.Along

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

lemma tone_controlled (hv : Controlled R d V) (N : ι → ℕ) :
    Controlled R d (fun i => tone (N i) (V i)) :=
  ⟨hv.rapid.mono fun _ hi => CubicDecay.tone_rapid hi _,
    hv.norm.congr (Eventually.of_forall fun _ => CubicDecay.tone_norm ..)⟩

lemma parts (hu : Angular R e₁ U) (hv : Angular R e₂ V)
    (ha : 0 < a) (hn : ∀ᶠ i in R.l, a ≤ R.h i * N i) (k : ℕ) :
    SlowSup.Bound R (e₁+e₂+4*k) (fun i => ‖osc (N i) (U i) (V i)‖) := by
  induction k generalizing U V e₁ e₂ with
  | zero => exact hu.base.conjugate.pair (tone_controlled hv.base N)
  | succ k ih =>
    have hl := ih hu.step hv
    have hr := ih hu hv.step
    have hs := hl.add (hr.lower (by omega))
    have hb := ((SlowSup.Bound.height R).mul hs).scale (inv_nonneg.mpr ha.le)
    refine (hb.lower (e₁ := e₁+e₂+4*((k+1:ℕ):ℤ)) (by omega)).mono
      (fun _ => norm_nonneg _) ?_
    filter_upwards [hu.base.rapid,hv.base.rapid,R.pos,hn] with i hi hj hp hh
    rw [le_inv_mul_iff₀ ha]
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans
      ((mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left
        (CubicDecay.parts hi hj _) hp.le))

lemma arbitrary (hu : Angular R e₁ U) (hv : Angular R e₂ V)
    (ha : 0 < a) (hn : ∀ᶠ i in R.l, a ≤ R.h i * N i) (d : ℤ) :
    SlowSup.Bound R d (fun i => ‖osc (N i) (U i) (V i)‖) := by
  refine (parts hu hv ha hn (d-e₁-e₂).toNat).lower ?_
  omega

lemma flat (hu : Angular R e₁ U) (hv : Angular R e₂ V)
    (ha : 0 < a) (hn : ∀ᶠ i in R.l, a ≤ R.h i * N i) :
    Away.Cost R true (fun i => osc (N i) (U i) (V i)) := by
  intro K
  obtain ⟨n,hk⟩ := exists_nat_gt K
  obtain ⟨C,hC,hb⟩ := arbitrary hu hv ha hn (↑(10*n:ℕ))
  have ht := (R.rpow (sub_pos.mpr hk)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [hb,R.pos,ht.eventually (ge_mem_nhds one_pos)] with i hi hp hh
  refine hi.2.trans ?_
  rw [zpow_natCast,pow_mul,SlowEnergy.root_power hp.le,← Real.rpow_natCast,
    show (n:ℝ) = ((n:ℝ)-K)+K by ring,Real.rpow_add hp,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hh

end Corner.SlowDemod
