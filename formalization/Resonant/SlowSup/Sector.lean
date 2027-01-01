module
public import Resonant.SlowSup.Rates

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

def Peak (R : Regime ι) (d : ℤ) (U : ι → Wave) :=
  ∃ X, Bound R d X ∧ ∀ᶠ i in R.l, ∀ z x, ‖U i z x‖ ≤ X i

structure Controlled (R : Regime ι) (d : ℤ) (U : ι → Wave) : Prop where
  rapid : ∀ᶠ i in R.l, rapidWave (U i)
  norm : Bound R d (fun i => waveNorm (U i))

def Angular (R : Regime ι) (d : ℤ) (U : ι → Wave) :=
  ∀ n : ℕ, Controlled R (d-6*n) (fun i => angle n (U i))

def Uniform (R : Regime ι) (d : ℤ) (U : ι → Wave) :=
  ∀ n : ℕ, Peak R (d-6*n) (fun i => angle n (U i))

structure Estimates (v : Normal) (S : Scale) (M : Cylinder) : Prop where
  cal : Calibrated v
  smooth : ModelSmooth M
  ground : ∃ γ, Ground v S γ
  regular : SlowEnergy.Regular S M

structure Input (R : Regime ι) (v : Normal) (M : Cylinder) (N : ι → ℕ) (U : ι → Wave) : Prop where
  sector : ∀ᶠ i in R.l, U i ∈ SlowSpan.sector v M (R.h i) (N i)
  bounded : Bound R 0 (fun i => waveNorm (U i))

lemma Input.rapid (hU : Input R v M N U) : ∀ᶠ i in R.l, rapidWave (U i) :=
  hU.sector.mono fun _ hi => SlowSpan.rapid hi

lemma Estimates.sizes (H : Estimates v S M) (hU : Input R v M N U) (n : ℕ) :
    Bound R (-6*n) (fun i => size S M (R.h i) (angle n (U i))) := by
  obtain ⟨_,hg⟩ := H.ground
  obtain ⟨C,hC,hb⟩ := SlowEnergy.bounds H.cal hg H.smooth H.regular n
  refine (((Bound.speed_pow R n).scale hC.le).mul' hU.bounded).mono
    (fun _ => size_nn ..) ?_
  filter_upwards [R.down.eventually hb,hU.sector] with i hi hi'
  exact hi _ _ hi'

lemma controlled_of_size (hr : ∀ᶠ i in R.l, rapidWave (U i))
    (hs : Bound R d (fun i => size S M (R.h i) (U i))) : Controlled R d U :=
  ⟨hr,hs.mono (fun _ => wave_nonneg _) (hr.mono fun _ hi => wave_le _ _ _ hi)⟩

lemma Estimates.angular (H : Estimates v S M) (hU : Input R v M N U) :
    Angular R 0 U := by
  intro n
  rw [zero_sub,← neg_mul]
  exact controlled_of_size (hU.rapid.mono fun _ hi => SlowEnergy.rapid hi n) (H.sizes hU n)

lemma peak_of_size (hr : ∀ᶠ i in R.l, rapidWave (U i))
    (hs : Bound R d (fun i => size S M (R.h i) (U i)))
    (ht : Bound R (d-6) (fun i => size S M (R.h i) (dx (U i)))) : Peak R (d-3) U := by
  have hp := Meridian.positive
  have ha := hs.scale (show (0:ℝ) ≤ 3*period by positivity)
  have hb := hs.scale (show (0:ℝ) ≤ 6*period by positivity)
  refine ⟨_,Bound.sqrt (d := d-3) ((ha.mul' hs).add (hb.mul' ht)),?_⟩
  filter_upwards [hr] with i hi z x
  have he := point (S := S) (M := M) (h := R.h i) hi le_rfl le_rfl z x
  exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans he)).mpr he

lemma Estimates.uniform (H : Estimates v S M) (hU : Input R v M N U) :
    Uniform R (-3) U := by
  intro n
  rw [show (-3:ℤ)-6*n = -6*n-3 by ring]
  refine peak_of_size (hU.rapid.mono fun _ hi => SlowEnergy.rapid hi n) (H.sizes hU n) ?_
  simpa only [SlowEnergy.next] using (H.sizes hU (n+1)).lower
    (show (-6:ℤ)*n-6 ≤ -6*((n+1:ℕ):ℤ) by omega)

end Corner.SlowSup
