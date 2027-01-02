module
public import Resonant.Counting.Bessel
public import TauCeti.MeasureTheory.Measure.OpenPos

@[expose] public noncomputable section
namespace Corner.Counting
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {A R K c a t : ℝ} {u z : E N} {S D : Set (E N)} {U : Family N}
    {f g φ : Field N} {n : ℕ}

variable {e : Fin n → Field N}

lemma mean_lower (hs : IsCompact S) (hf : ContinuousOn f S) (a : ℝ) :
    (volume.real S)^2 * a^2 ≤ 2*volume.real S * (∫ z in S, (f z - a)^2) +
      2*(∫ z in S, f z)^2 := by
  let v := volume.real S
  have hv : 0 ≤ v := measureReal_nonneg
  have hi : IntegrableOn (fun z => (f z-a)^2) S volume := ((hf.sub (continuousOn_const (c := a))).pow 2).integrableOn_compact hs
  have ht : IntegrableOn (fun z => a*f z) S volume := (hf.integrableOn_compact hs).const_mul _
  have hc : IntegrableOn (fun _ => 3/4*a^2) S volume :=
    integrableOn_const hs.measure_lt_top.ne
  have hp := integral_nonneg (μ := volume.restrict S)
    (f := fun z => (f z - a)^2 + a*f z - 3/4*a^2) (fun z => by change 0 ≤ (f z - a)^2 + a*f z - 3/4*a^2; nlinarith [sq_nonneg (f z-a/2)])
  have hsum : Integrable (fun z => (f z-a)^2 + a*f z) (volume.restrict S) := Integrable.add hi ht
  rw [integral_sub hsum hc,integral_add hi ht,integral_const_mul,setIntegral_const,
    smul_eq_mul] at hp
  unfold v at *
  nlinarith only [mul_nonneg hv hp,sq_nonneg ((∫ z in S, f z) - v*a/2)]

lemma Frame.at_center (he : Frame d e) (hd : Geometry d) (hr : 0 < r)
    (hs : closedBall x r ⊆ d.Ω) :
    volume.real (closedBall (0:E N) r) * (∑ i, e i x ^ 2) ≤
      2 * (∑ i, ∫ z in closedBall (0:E N) r, (e i (x+z)-e i x)^2) + 2 := by
  let S := closedBall (0:E N) r
  have hc i : ContinuousOn (fun z => e i (x+z)) S := by
    intro z hz
    have hz' : x+z ∈ closedBall x r := by
      simpa [mem_closedBall,dist_eq_norm,S] using hz
    exact (((he.reg i).1 _ (subset_closure (hs hz'))).continuousAt.comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mean_lower (isCompact_closedBall 0 r) (hc i) (e i x))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at ht
  have hp : 0 < volume.real S := (measureReal_ball_pos volume 0 hr).trans_le
    (measureReal_mono ball_subset_closedBall (isCompact_closedBall 0 r).measure_lt_top.ne)
  apply le_of_mul_le_mul_left _ hp
  unfold S
  linarith only [ht,he.bessel hd hs]

end Corner.Counting
