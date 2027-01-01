module
public import Resonant.SlowSup.Sector
public import Resonant.CubicDecay.Product

@[expose] public noncomputable section
namespace Corner.SlowSup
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

lemma Controlled.congr (hu : Controlled R d U) (he : ∀ᶠ i in R.l, V i = U i) :
    Controlled R d V := ⟨(he.and hu.rapid).mono fun _ hi => hi.1.symm ▸ hi.2,
      hu.norm.congr (he.mono fun _ hi => congrArg _ hi)⟩

lemma Controlled.lower (hu : Controlled R d U) (he : e₁ ≤ d) :
    Controlled R e₁ U := ⟨hu.rapid,hu.norm.lower he⟩

lemma Controlled.add (hu : Controlled R d U) (hv : Controlled R d V) :
    Controlled R d (fun i => U i+V i) :=
  ⟨(hu.rapid.and hv.rapid).mono fun _ hi => add_rapid hi.1 hi.2,
    (hu.norm.add hv.norm).mono (fun _ => wave_nonneg _) ((hu.rapid.and hv.rapid).mono
      fun _ hi => Trial.wave_add hi.1 hi.2)⟩

lemma Controlled.conjugate (hu : Controlled R d U) : Controlled R d (fun i => star (U i)) :=
  ⟨hu.rapid.mono fun _ hi => star_rapid hi,
    hu.norm.congr (Eventually.of_forall fun _ => CubicDecay.wave_star _)⟩

lemma Controlled.pair (hu : Controlled R e₁ U) (hv : Controlled R e₂ V)
    (he : d ≤ e₁ + e₂ := by omega) :
    Bound R d (fun i => ‖bracket (U i) (V i)‖) :=
  (hu.norm.mul' hv.norm he).mono (fun _ => norm_nonneg _) ((hu.rapid.and hv.rapid).mono
    fun _ hi => norm_bound hi.1 hi.2)

lemma Controlled.mul (hu : Controlled R e₁ U) (hv : ∀ᶠ i in R.l, rapidWave (V i))
    (hp : Peak R e₂ V) (he : d ≤ e₂ + e₁ := by omega) :
    Controlled R d (fun i => V i * U i) := by
  obtain ⟨A,hA,ha⟩ := hp
  refine ⟨(hv.and hu.rapid).mono fun _ hi => mul_rapid hi.1 hi.2,
    (hA.mul' hu.norm he).mono (fun _ => wave_nonneg _) ?_⟩
  filter_upwards [hv,hu.rapid,ha] with i hi hj hh
  exact Carrier.product_norm hi hj hh

lemma Angular.base (hu : Angular R d U) : Controlled R d U := by
  simpa only [Nat.cast_zero,mul_zero,sub_zero,angle,Function.iterate_zero_apply] using hu 0

lemma Angular.step (hu : Angular R d U) : Angular R (d-6) (fun i => dx (U i)) := by
  intro n
  have he := hu (n+1)
  rw [show d-6*((n+1:ℕ):ℤ) = d-6-6*n by omega] at he
  simpa only [angle,Function.iterate_succ_apply] using he

lemma Uniform.step (hu : Uniform R d U) : Uniform R (d-6) (fun i => dx (U i)) := by
  intro n
  have he := hu (n+1)
  rw [show d-6*((n+1:ℕ):ℤ) = d-6-6*n by omega] at he
  simpa only [angle,Function.iterate_succ_apply] using he

lemma Angular.conjugate (hu : Angular R d U) : Angular R d (fun i => star (U i)) :=
  fun n => (hu n).conjugate.congr (hu.base.rapid.mono fun _ hi => CubicDecay.iterate_star hi n)

lemma Angular.mul (hu : Angular R e₁ U) (hv : ∀ᶠ i in R.l, rapidWave (V i))
    (hp : Uniform R e₂ V) : Angular R (e₂+e₁) (fun i => V i * U i) := by
  intro n
  induction n generalizing e₁ e₂ U V with
  | zero =>
    have ht := hp 0
    rw [Nat.cast_zero,mul_zero,sub_zero] at ht
    rw [Nat.cast_zero,mul_zero,sub_zero]
    exact hu.base.mul hv (V := V) ht
  | succ n ih =>
    have hl := ih hu (hv.mono fun _ hi => dx_rapid hi) hp.step
    have hr := ih hu.step hv hp
    refine ((hl.lower (e₁ := e₂+e₁-6*((n+1:ℕ):ℤ)) (by omega)).add
      (hr.lower (by omega))).congr ?_
    filter_upwards [hv,hu.base.rapid] with i hi hj
    simp only [angle,Function.iterate_succ_apply,CubicDecay.dx_mul hi hj,
      CubicDecay.iterate_add (mul_rapid (dx_rapid hi) hj) (mul_rapid hi (dx_rapid hj))]

end Corner.SlowSup
