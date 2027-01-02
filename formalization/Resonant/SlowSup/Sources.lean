module
public import Resonant.SlowSup.Product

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

open CubicDecay (blend blend_step blend_bound)
variable {P : Strip.Field}

lemma with_symbol (hm : ModelSmooth M) (hP : Band.Smooth P)
    (hp : ∀ᶠ i in R.l, Words.Multiplier (blend M (R.h i) P))
    (hu : Angular R d U) :
    Angular R d (fun i => Strip.asWave (blend M (R.h i) P) * U i) := by
  intro n
  induction n generalizing P d U with
  | zero =>
    obtain ⟨C,hC,hc⟩ := blend_bound hm hP
    rw [Nat.cast_zero,mul_zero,sub_zero]
    refine ⟨(hp.and hu.base.rapid).mono fun _ hi => hi.1.2 hi.2,
      (hu.base.norm.scale hC.le).mono (fun _ => wave_nonneg _) ?_⟩
    filter_upwards [R.down.eventually hc,hp,hu.base.rapid] with i hi hj hk
    refine Carrier.monotone_norm (hj.2 hk) hk ?_
    intro z x
    rw [angle,Function.iterate_zero_apply,Pi.mul_apply,Pi.mul_apply,norm_mul,Strip.asWave,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hi _) (norm_nonneg _)
  | succ n ih =>
    have ht := R.down.eventually (blend_step hm hP)
    have hq : ∀ᶠ i in R.l, Words.Multiplier (blend M (R.h i) (slope .angle P)) := by
      filter_upwards [ht,hp] with i hi hj
      rw [← hi hj]
      exact hj.slope' _
    have hl := ih (hP.partial (0,1)) hq hu
    have hr := ih hP hp hu.step
    refine ((hl.lower (e₁ := d-6*((n+1:ℕ):ℤ)) (by omega)).add
      (hr.lower (by omega))).congr ?_
    filter_upwards [ht,hp,hq,hu.base.rapid] with i hi hj hk hl
    have he := Words.leibniz hj.1 .angle hl
    rw [hi hj] at he
    simp only [angle,Function.iterate_succ_apply,show dx _ = _ from he,Words.gen,
      CubicDecay.iterate_add (hk.2 hl) (hj.2 (dx_rapid hl))]
    rfl

lemma Angular.source (hu : Angular R d U) (hm : ModelSmooth M) :
    Angular R d (fun i => Carrier.mult M (R.h i) (U i)) := by
  have he := with_symbol hm (Band.src_smooth (Strip.frame hm))
    ((R.down.eventually (Strip.valid hm)).mono fun _ hi => CubicDecay.multiplier hi) hu
  simp only [Strip.asWave,CubicDecay.value,Pi.mul_def] at he
  exact he

lemma sourceK_eq (M : Cylinder) (h : ℝ) (u : Wave) :
    sourceK M h u = Carrier.mult M h (u * star u) := by
  funext z x
  simp only [sourceK,Carrier.mult,Pi.mul_apply,Pi.star_apply,mul_assoc]

lemma sourceW_eq (M : Cylinder) (h : ℝ) (u : Wave) :
    sourceW M h u = Carrier.mult M h (u * u) := by
  funext z x
  simp only [sourceW,Carrier.mult,Pi.mul_apply,sq]

theorem Estimates.sources (H : Estimates v S M) (hu : Input R v M N U) :
    Angular R (-3) (fun i => sourceK M (R.h i) (U i)) ∧
    Angular R (-3) (fun i => sourceW M (R.h i) (U i)) := by
  simp only [sourceK_eq,sourceW_eq]
  have ha := H.angular hu
  have hp := H.uniform hu
  exact ⟨(ha.conjugate.mul hu.rapid hp).source H.smooth,(ha.mul hu.rapid hp).source H.smooth⟩

end Corner.SlowSup
