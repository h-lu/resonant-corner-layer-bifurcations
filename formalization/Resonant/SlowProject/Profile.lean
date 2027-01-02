module
public import Resonant.SlowProject.Reserve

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

structure Profile (R : Regime ι) (U : ι → Wave) : Prop where
  angular : Angular R 0 U
  uniform : Uniform R (-3) U

lemma profile (H : Estimates v S M) (hu : Input R v M N U) : Profile R U :=
  ⟨H.angular hu,H.uniform hu⟩

lemma projected_sizes (H : Estimates v S M) (hu : Input R v M N U) (n : ℕ) :
    SlowSup.Bound R (-6*n) (fun i => size S M (R.h i) (angle n (bottomWave S (U i)))) := by
  obtain ⟨_,hg⟩ := H.ground
  refine (H.sizes hu n).mono (fun _ => size_nn ..) ?_
  filter_upwards [hu.rapid] with i hi
  rw [commutes S hi]
  exact contraction hg (SlowEnergy.rapid hi n) _ _

theorem projected (H : Estimates v S M) (hu : Input R v M N U) :
    Profile R (fun i => bottomWave S (U i)) := by
  have hr := hu.rapid.mono fun _ hi => main_rapid S hi
  constructor
  · intro n
    rw [zero_sub,← neg_mul]
    exact controlled_of_size (hr.mono fun _ hi => SlowEnergy.rapid hi n) (projected_sizes H hu n)
  intro n
  rw [show (-3:ℤ)-6*n = -6*n-3 by ring]
  refine peak_of_size (hr.mono fun _ hi => SlowEnergy.rapid hi n) (projected_sizes H hu n) ?_
  simpa only [SlowEnergy.next] using (projected_sizes H hu (n+1)).lower
    (show (-6:ℤ)*n-6 ≤ -6*((n+1:ℕ):ℤ) by omega)

theorem error_size (H : Estimates v S M) (hu : Input R v M N U) :
    SlowSup.Bound R 9 (fun i => size S M (R.h i) (restWave S (U i))) := by
  obtain ⟨γ,hg⟩ := H.ground
  have hp := margin_pos hg
  have ht := ((SlowSup.Bound.height R).mul' hu.bounded (d := 9))
  have hk := ((SlowSup.Bound.pow R 9).scale (price_nn M)).mul' (H.sizes hu 0) (d := 9)
  refine ((ht.add hk).scale (show 0 ≤ (8*margin S γ)⁻¹ by positivity)).mono
    (fun _ => size_nn ..) ?_
  filter_upwards [R.down.eventually (Strip.valid H.smooth),R.down.eventually (H.regular 0),
    hu.sector] with i hd he hi
  exact remainder_bound H.cal hg H.smooth hd he hi

theorem error (H : Estimates v S M) (hu : Input R v M N U) :
    Controlled R 9 (fun i => U i - bottomWave S (U i)) :=
  controlled_of_size (hu.rapid.mono fun _ hi => rem_rapid S hi) (error_size H hu)

lemma Profile.peak (hu : Profile R U) : Peak R (-3) U := by
  simpa only [Nat.cast_zero,mul_zero,sub_zero,angle,Function.iterate_zero_apply] using hu.uniform 0

lemma Profile.conjugate (hu : Profile R U) : Profile R (fun i => star (U i)) := by
  refine ⟨hu.angular.conjugate,fun n => ?_⟩
  obtain ⟨X,hX,hb⟩ := hu.uniform n
  refine ⟨X,hX,?_⟩
  filter_upwards [hb,hu.angular.base.rapid] with i hi hj z x
  simpa only [angle,CubicDecay.iterate_star hj,Pi.star_apply,norm_star] using hi z x

end Corner.SlowProject
