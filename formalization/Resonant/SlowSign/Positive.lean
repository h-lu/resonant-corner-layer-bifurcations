module
public import Resonant.SlowSign.Data

@[expose] public noncomputable section
namespace Corner.SlowSign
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

lemma moments (hv : Calibrated v) (hm : ModelSmooth M) :
    ∃ p q, ResolventMoment v 0 p ∧ ResolventMoment v 4 q ∧ 0 < -(4*p+2*q) := by
  obtain ⟨_,⟨p,q,hp,hq,rfl,hk⟩,_⟩ := bstar hv hm
  rw [neg_mul,← mul_neg] at hk
  exact ⟨p,q,hp,hq,pos_of_mul_pos_right hk (average_positive hm).le⟩

lemma sample_positive (H : Estimates v S M) (ht : M.toroidal = true) (hw : Waves v M L ψ)
    (hz : ZeroBound v M) :
    ∃ c > 0, ∀ᶠ i in (regime v M).l, c ≤ -4*i.b false-2*i.b true := by
  obtain ⟨p,q,hp,hq,hk⟩ := moments H.cal H.smooth
  let c := -(4*p+2*q) * SlowMass.floorValue S M / 2
  have hc : 0 < c := half_pos (mul_pos hk (SlowMass.floor_pos S M))
  have hf := asymptotic H ht hw hz (σ := false) hp
  have hg := asymptotic H ht hw hz (σ := true) hq
  refine ⟨c,hc,?_⟩
  have he : 0 < c/6 := by positivity
  filter_upwards [hf.eventually (ge_mem_nhds he),hg.eventually (ge_mem_nhds he),
    SlowMass.positive H input mass] with i hi hj hs
  have hh := mul_le_mul_of_nonneg_left hs hk.le
  have h₀ : -(4*p+2*q) * SlowMass.floorValue S M = 2*c := by unfold c; ring
  linarith only [h₀,hh,(abs_le.mp hi).2,(abs_le.mp hj).2]

theorem positive (H : Estimates v S M) (ht : M.toroidal = true) (hw : Waves v M L ψ)
    (hz : ZeroBound v M) : SlowSpan.Positive v M := by
  obtain ⟨c,hc,he⟩ := sample_positive H ht hw hz
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_comap.mp he] with h hh m ha hm u hu hn Q hQ
  obtain ⟨p,q,⟨w,hi,hp⟩,⟨y,hj,hq⟩,rfl⟩ := hQ
  let i : Sample v M := ⟨h,m,u,ha,hm,hu,hn,(fun σ => if σ then y else w),
    (fun σ => if σ then q else p),by rintro (_|_) <;> assumption,by rintro (_|_) <;> assumption⟩
  exact hh i rfl

theorem low (H : Estimates v S M) (ht : M.toroidal = true) (hw : Waves v M L ψ)
    (hs : SeparateDegrees v M) (hz : ZeroBound v M) : LowMeridian v M L :=
  SlowSpan.low H.cal H.smooth ht hw hs (positive H ht hw hz)

end Corner.SlowSign
