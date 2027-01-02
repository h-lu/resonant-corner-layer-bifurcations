module
public import Resonant.SlowSource.Replacement

@[expose] public noncomputable section
namespace Corner.SlowSource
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

def rhs (σ : Bool) (M : Cylinder) (h : ℝ) (u : Wave) :=
  if σ then sourceW M h u else sourceK M h u

def partner (σ : Bool) (f : Wave) := if σ then f else star f

def coefficient (σ : Bool) (M : Cylinder) (a : ℝ → ℂ) : ℝ → ℂ :=
  (a * (if σ then a else star a)) * Carrier.weight M

def amp (σ : Bool) (S : Scale) (M : Cylinder) (u : Wave) :=
  coefficient σ M (amplitude S u)

lemma circular_amp (σ : Bool) (S : Scale) (hm : ModelSmooth M) (hu : rapidWave u) :
    Circular (amp σ S M u) := by
  have ha := circular S hu
  cases σ
  · exact (ha.mul ha.conj).mul (Carrier.nzero hm)
  · exact (ha.mul ha).mul (Carrier.nzero hm)

lemma rhs_eq (σ : Bool) (M : Cylinder) (h : ℝ) (u : Wave) :
    rhs σ M h u = Carrier.mult M h (u * partner σ u) := by
  cases σ
  · exact sourceK_eq ..
  · exact sourceW_eq ..

lemma main_eq (hg : Ground v S γ) (σ : Bool) (M : Cylinder) (u : Wave) :
    Carrier.base M (bottomWave S u * partner σ (bottomWave S u)) =
      tensor (forcingLine v) (amp σ S M u) := by
  funext z x
  rcases hg.first with hk|hk <;> cases σ <;>
    simp [Carrier.base,bottomWave,pureWave,partner,amp,coefficient,forcingLine,
      tensor,hk,axial,Meridian.angular] <;> ring

lemma partner_profile (hu : Profile R U) (σ : Bool) : Profile R (fun i => partner σ (U i)) := by
  cases σ
  · exact hu.conjugate
  · exact hu

lemma partner_error (he : Controlled R 9 (fun i => U i-P i)) (σ : Bool) :
    Controlled R 9 (fun i => partner σ (U i) - partner σ (P i)) := by
  cases σ
  · exact he.conjugate.congr (Eventually.of_forall fun i => (star_sub ..).symm)
  · exact he

theorem replacement (H : Estimates v S M) (hu : Input R v M N U) (σ : Bool) :
    Controlled R 6 (fun i => rhs σ M (R.h i) (U i) -
      tensor (forcingLine v) (amp σ S M (U i))) := by
  obtain ⟨_,hg⟩ := H.ground
  have hp := projected H hu
  have he := SlowProject.error H hu
  simp only [rhs_eq,← main_eq hg]
  exact replace_product H.smooth (profile H hu) hp (partner_profile hp σ) he (partner_error he σ)

lemma sources (H : Estimates v S M) (hu : Input R v M N U) (σ : Bool) :
    Angular R (-3) (fun i => rhs σ M (R.h i) (U i)) := by
  cases σ
  · exact (H.sources hu).1
  · exact (H.sources hu).2

end Corner.SlowSource
