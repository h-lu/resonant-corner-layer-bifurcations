module
public import Resonant.SlowSup.Sources
public import Resonant.GroundSlice.Bounds

@[expose] public noncomputable section
namespace Corner.SlowProject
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

def bottomWave (S : Scale) (u : Wave) := pureWave S (amplitude S u)
def restWave (S : Scale) (u : Wave) := u-bottomWave S u

lemma main_rapid (S : Scale) (hu : rapidWave u) : rapidWave (bottomWave S u) :=
  GroundSlice.rapid S (circular S hu)

lemma rem_rapid (S : Scale) (hu : rapidWave u) : rapidWave (restWave S u) :=
  sub_rapid hu (main_rapid S hu)

lemma lift_eq (S : Scale) (hu : rapidWave u) :
    Meridian.lift S hu = Meridian.lift S (main_rapid S hu) + Meridian.lift S (rem_rapid S hu) := by
  apply J_injective S.L S.A
  apply Rep.eq (f := bottomWave S u + restWave S u)
  · rw [show bottomWave S u + restWave S u = u from add_sub_cancel ..]
    exact (lifted S hu).val
  rw [map_add]
  exact Rep.add (lifted S (main_rapid S hu)).val (lifted S (rem_rapid S hu)).val

lemma main (S : Scale) (hu : rapidWave u) : Bottom (Meridian.lift S (main_rapid S hu)) :=
  bottom (d := amplitude S u) (lifted S _).val

lemma remainder (S : Scale) (hu : rapidWave u) : Rest (Meridian.lift S (rem_rapid S hu)) := by
  rw [show Meridian.lift S (rem_rapid S hu) =
    Meridian.lift S hu - Meridian.lift S (main_rapid S hu) by
      exact (eq_sub_iff_add_eq.mpr (by rw [add_comm,← lift_eq]))]
  exact GroundSlice.project (U := u) (lifted S hu).val (lifted S _).val

theorem mass_split (hg : Ground v S γ) (hu : rapidWave u) (M : Cylinder) :
    waveNorm u ^ 2 = waveNorm (bottomWave S u) ^ 2 + waveNorm (restWave S u) ^ 2 := by
  have he := (main S hu).mass_add (remainder S hu) hg M
  rw [← lift_eq S hu,Rayleigh.mass,Rayleigh.mass,Rayleigh.mass,
    (show Rep _ u from (lifted S hu).val).norm_sq,
    (show Rep _ (bottomWave S u) from (lifted S (main_rapid S hu)).val).norm_sq,
    (show Rep _ (restWave S u) from (lifted S (rem_rapid S hu)).val).norm_sq,← mul_add] at he
  exact mul_left_cancel₀ Meridian.positive.ne' he

theorem contraction (hg : Ground v S γ) (hu : rapidWave u) (M : Cylinder) (h : ℝ) :
    size S M h (bottomWave S u) ≤ size S M h u := by
  rw [SlowEnergy.size_eq _ _ _ (main_rapid S hu),SlowEnergy.size_eq _ _ _ hu]
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  rw [lift_eq S hu,(main S hu).weight_add (remainder S hu) hg]
  exact le_add_of_nonneg_right (weight_nn ..)

lemma deriv_amplitude (S : Scale) (hu : rapidWave u) :
    deriv (amplitude S u) = amplitude S (dx u) := by
  have hd : dx (axial (S.L.φ 0)) = 0 := by
    funext z x
    exact (hasDerivAt_const x ((S.L.φ 0 z:ℝ):ℂ)).deriv
  funext x
  rw [amplitude,(integral_dx (mul_rapid (axial_zero S) hu) x).deriv,
    CubicDecay.dx_mul (axial_zero S) hu,hd,zero_mul,zero_add]
  rfl

lemma commutes (S : Scale) (hu : rapidWave u) (n : ℕ) :
    angle n (bottomWave S u) = bottomWave S (angle n u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [SlowEnergy.next,ih,SlowEnergy.next,bottomWave,pureWave,
      Carrier.tensor_x _ (circular _ (SlowEnergy.rapid hu n)),
      deriv_amplitude S (SlowEnergy.rapid hu n)]
    rfl

end Corner.SlowProject
