module
public import Resonant.SlowProject.Split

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

lemma free_rest (hv : Calibrated v) (hg : Ground v S γ) (hu : rapidWave u)
    (M : Cylinder) (h : ℝ) :
    (SlowEnergy.free v S M h (restWave S u) u).re =
      (SlowEnergy.free v S M h (restWave S u) (restWave S u)).re := by
  have hw := rem_rapid S hu
  have ha := (main S hu).central_zero (remainder S hu) hg M h
  have hb := (main S hu).mass_zero (remainder S hu) hg M
  unfold GroundBand.cross at ha
  have hr : Rep (J S.A (Meridian.lift S hw)) (restWave S u) := (lifted S hw).val
  have hs : Rep (J S.A (Meridian.lift S hu)) u := (lifted S hu).val
  apply mul_left_cancel₀ Meridian.positive.ne'
  rw [← Complex.re_ofReal_mul,← Complex.re_ofReal_mul,
    SlowEnergy.free_eq hv hg.potential hw hu,SlowEnergy.free_eq hv hg.potential hw hw,
    FlatForm.core,FlatForm.core,mul_add,mul_add,mul_div_cancel₀ _ period_ne,
    mul_div_cancel₀ _ period_ne,mul_left_comm _ (v.a:ℂ),mul_left_comm (period:ℂ) (v.a:ℂ),
    ← hr.scalar hs,← hr.scalar hr,lift_eq S hu,map_add,map_add,inner_add_right,inner_add_right,
    Complex.add_re,Complex.add_re,Complex.add_re,Complex.re_ofReal_mul,Complex.add_re,
    Complex.re_ofReal_mul,ha,hb,zero_add,zero_add]

lemma coercive (hv : Calibrated v) (hg : Ground v S γ) (hu : rapidWave u)
    (M : Cylinder) (h : ℝ) :
    8 * margin S γ * size S M h (restWave S u)^2 ≤
      (SlowEnergy.free v S M h (restWave S u) u).re := by
  have hw := rem_rapid S hu
  rw [free_rest hv hg hu]
  apply le_of_mul_le_mul_left _ Meridian.positive
  rw [mul_left_comm period,SlowEnergy.size_sq _ _ _ hw,mul_div_cancel₀ _ Meridian.positive.ne',
    SlowEnergy.free_diag hv hg.potential hw]
  exact ((remainder S hu).reserve hg M h).trans (le_add_of_nonneg_right
    (mul_nonneg hv.a_pos.le (mul_nonneg Meridian.positive.le (sq_nonneg _))))

lemma remainder_bound (hv : Calibrated v) (hg : Ground v S γ) (hm : ModelSmooth M)
    (hd : Strip.Valid M h) (ht : Thin S M h 0) (hu : u ∈ SlowSpan.sector v M h m) :
    size S M h (restWave S u) ≤ (8 * margin S γ)⁻¹ *
      (h * waveNorm u + price M * tenth h^9 * size S M h u) := by
  have hr := SlowSpan.rapid hu
  have hw := rem_rapid S hr
  obtain ⟨f,hf,hb,he⟩ := SlowSpan.equation hd hg.potential hu
  have hc := coercive hv hg hr M h
  have ht' := ht.change_bound le_rfl hm hd hw hr
  have hp := margin_pos hg
  have hs := size_nn S M h (restWave S u)
  rw [le_inv_mul_iff₀ (by positivity)]
  rcases hs.eq_or_lt with hz|hz
  · rw [← hz,mul_zero]
    exact add_nonneg (mul_nonneg hd.hp.le (wave_nonneg _)) (mul_nonneg
      (mul_nonneg (price_nn _) (pow_nonneg (root_pos hd.hp).le _)) (size_nn ..))
  apply le_of_mul_le_mul_right _ hz
  rw [mul_assoc,← sq,add_mul]
  have hu' := he _ hw
  rw [SlowEnergy.split hv hg.potential hd hw hr] at hu'
  rw [eq_sub_of_add_eq hu'] at hc
  refine hc.trans ((Complex.re_le_norm _).trans ((norm_sub_le ..).trans (add_le_add ?_ ht')))
  rw [mul_comm (h * waveNorm u)]
  exact (norm_bound hw (SlowSpan.rapid hf)).trans (mul_le_mul (wave_le _ _ _ hw)
    hb (wave_nonneg _) hs)

end Corner.SlowProject
