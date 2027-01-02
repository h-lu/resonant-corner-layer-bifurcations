module
public import Resonant.SlowProject.Profile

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
open Carrier (Radial Circular forcingLine weight)
variable {F₀ G₀ : Line} {a₀ a₁ : ℝ → ℂ} {D₀ D₁ : ι → ℝ → ℂ} {P Q : ι → Wave}

lemma difference (hm : ModelSmooth M) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z x, |multiplier M h z x-Nzero M x| ≤ tenth h^9 := by
  obtain ⟨C,hC,hb⟩ := Band.mult_uniform hm
  filter_upwards [hb,SlowEnergy.small,(SlowField.suppress 2 C).eventually
    (ge_mem_nhds one_pos)] with h he hs ht z x
  refine (he z x).trans ?_
  calc
    _ = tenth h^9 * (tenth h * (C * (1+2*Rlog h)^2)) := by
      rw [Trial.rate,Trial.width,← mul_assoc (tenth h^9),← pow_succ,hs.2.2.1]
      ring
    _ ≤ _ := mul_le_of_le_one_right (pow_nonneg hs.1.le _) ht

lemma mult_error (hm : ModelSmooth M) (hu : Controlled R d U) :
    Controlled R (9+d) (fun i => Carrier.mult M (R.h i) (U i) - Carrier.base M (U i)) := by
  have hr := R.down.eventually (Strip.valid hm)
  have hh : ∀ᶠ i in R.l, rapidWave (Carrier.mult M (R.h i) (U i) - Carrier.base M (U i)) :=
    (hr.and hu.rapid).mono fun _ hi => sub_rapid (hi.1.mult_rapid hi.2) (hi.1.nzero_mul hi.2)
  refine ⟨hh,((SlowSup.Bound.pow R 9).mul hu.norm).mono (fun _ => wave_nonneg _) ?_⟩
  filter_upwards [hh,hu.rapid,R.down.eventually (difference hm)] with i hi hj hk
  refine Carrier.monotone_norm hi hj ?_
  intro z x
  simp only [Pi.sub_apply,Carrier.mult,Carrier.base,Carrier.weight,← sub_mul,
    ← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hk _ _) (norm_nonneg _)

lemma mult (hm : ModelSmooth M) (hu : Controlled R d U) :
    Controlled R d (fun i => Carrier.mult M (R.h i) (U i)) := by
  obtain ⟨C,hC,hb⟩ := CubicDecay.blend_bound hm (Band.src_smooth (Strip.frame hm))
  have hr := (R.down.eventually (Strip.valid hm)).and hu.rapid
  refine ⟨hr.mono fun _ hi => hi.1.mult_rapid hi.2,
    (hu.norm.scale hC.le).mono (fun _ => wave_nonneg _) ?_⟩
  filter_upwards [hr,R.down.eventually hb] with i hi he
  apply Carrier.monotone_norm (hi.1.mult_rapid hi.2) hi.2
  intro z x
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,← CubicDecay.value]
  exact mul_le_mul_of_nonneg_right (he _) (norm_nonneg _)

lemma product_error (hu : Profile R U) (hq : Profile R Q)
    (he : Controlled R 9 (fun i => U i - P i)) (hf : Controlled R 9 (fun i => V i - Q i)) :
    Controlled R 6 (fun i => U i * V i - P i * Q i) := by
  have ha := hf.mul hu.angular.base.rapid hu.peak (d := 6)
  have hb := he.mul hq.angular.base.rapid hq.peak (d := 6)
  refine (ha.add hb).congr (Eventually.of_forall fun i => ?_)
  ring

lemma replace_product (hm : ModelSmooth M) (hu : Profile R U) (hp : Profile R P)
    (hq : Profile R Q) (he : Controlled R 9 (fun i => U i - P i))
    (hf : Controlled R 9 (fun i => V i - Q i)) :
    Controlled R 6 (fun i => Carrier.mult M (R.h i) (U i * V i) - Carrier.base M (P i * Q i)) := by
  have ha := mult hm (product_error hu hq he hf)
  have hb := mult_error hm (hq.angular.base.mul hp.angular.base.rapid hp.peak (d := -3))
  refine (ha.add hb).congr (Eventually.of_forall fun i => ?_)
  funext z x
  simp only [Carrier.mult,Pi.add_apply,Pi.sub_apply]
  ring

end Corner.SlowSource
