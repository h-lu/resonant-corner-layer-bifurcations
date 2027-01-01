module
public import Resonant.SlowEnergy.Scale

@[expose] public noncomputable section
namespace Corner.SlowEnergy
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

def free (v : Normal) (S : Scale) (M : Cylinder) (h : ℝ) (w u : Wave) : ℂ :=
  cell 1 1 1 w u + (((h*M.ρ)^2:ℝ):ℂ) * cell 1 2 2 w u +
    2 * cell (GraphBounds.wall S 0) 0 0 w u + v.a * bracket w u

lemma free_eq (hv : Calibrated v) (hs : S.L.potential = v.lower)
    (hw : rapidWave w) (hu : rapidWave u) (M : Cylinder) (h : ℝ) :
    free v S M h w u = FlatForm.core S M h hw hu + v.a * bracket w u := by
  rw [GraphBounds.central hv hs hw hu]
  rfl

lemma free_diag (hv : Calibrated v) (hs : S.L.potential = v.lower)
    (hu : rapidWave u) (M : Cylinder) (h : ℝ) :
    period * (free v S M h u u).re =
      Rayleigh.energy (central S M h) (Meridian.lift S hu) + v.a * (period * waveNorm u^2) := by
  have he := read (Meridian.mem hu)
  rw [← Complex.re_ofReal_mul,free_eq hv hs hu hu,FlatForm.core,
    mul_add,mul_div_cancel₀ _ period_ne,mul_left_comm _ (v.a:ℂ),← he.scalar he,
    inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,he.norm_sq,Complex.add_re,
    Complex.re_ofReal_mul,Complex.ofReal_re]
  rfl

lemma size_formula (hv : Calibrated v) (hs : S.L.potential = v.lower)
    (hu : rapidWave u) (M : Cylinder) (h : ℝ) :
    size S M h u ^ 2 = (free v S M h u u).re + (S.d-v.a)*waveNorm u^2 := by
  rw [size_sq _ _ _ hu,div_eq_iff Meridian.positive.ne',mul_comm _ period,mul_add,
    free_diag hv hs hu,Rungs.weight,Rayleigh.mass,J_lift,(read (Meridian.mem hu)).norm_sq]
  ring

lemma lower (hv : Calibrated v) (hg : Ground v S γ)
    (M : Cylinder) (h : ℝ) (u : graph S.A) :
    GroundBand.angularEnergy M h u ≤ Rayleigh.energy (central S M h) u +
      v.a * Rayleigh.mass u := by
  apply hasSum_le _ (GroundBand.kinetic M h u)
    ((Rungs.series S M h u).add ((Rungs.mass_sum S u).mul_left v.a))
  intro p
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Meridian.amount_nonneg ..)
  unfold Rungs.symbol
  by_cases hp : p.1 = 0
  · rw [hp,hg.bottom]; linarith
  linarith only [hg.gap _ hp,hg.pos,hv.a_pos]

lemma kinetic (hv : Calibrated v) (hg : Ground v S γ) (hu : rapidWave u)
    (M : Cylinder) (h : ℝ) :
    (h*M.ρ*waveNorm (dx u))^2 ≤ (free v S M h u u).re := by
  have he := lower hv hg M h (Meridian.lift S hu)
  have hx : Rep (Meridian.X S.A (Meridian.lift S hu)) (dx u) := (lifted S hu).x
  rw [GroundBand.angularEnergy,hx.norm_sq,Rayleigh.mass,J_lift,
    (read (Meridian.mem hu)).norm_sq] at he
  apply le_of_mul_le_mul_left _ Meridian.positive
  rw [free_diag hv hg.potential hu,mul_pow,mul_left_comm period]
  exact he

end Corner.SlowEnergy
