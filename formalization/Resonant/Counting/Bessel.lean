module
public import Resonant.Physical.Space

@[expose] public noncomputable section
namespace Corner.Counting
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {A R K c a t : ℝ} {u z : E N} {S D : Set (E N)} {U : Family N}
    {f g φ : Field N} {n : ℕ}

open Physical
variable {e : Fin n → Field N}

structure Frame (d : Data N) (e : Fin n → Field N) : Prop where
  reg : ∀ i, ClassicalField d (e i)
  unit : ∀ i, Pairing d (e i) (e i) = 1
  orth : ∀ i j, i ≠ j → Pairing d (e i) (e j) = 0

lemma Frame.rep (he : Frame d e) (hd : Geometry d) :
    ∃ v : Fin n → H d, Orthonormal ℝ v ∧
      ∀ i, ⇑(v i) =ᵐ[volume.restrict d.Ω] e i := by
  have hc i : ContinuousOn (e i) d.closed :=
    fun x hx => ((he.reg i).1 _ hx).continuousAt.continuousWithinAt
  let v (i) := (mem_of_continuous hd (hc i)).toLp (e i)
  have hv i : ⇑(v i) =ᵐ[volume.restrict d.Ω] e i := MemLp.coeFn_toLp ..
  refine ⟨v,orthonormal_iff_ite.mpr fun i j => ?_,hv⟩
  rw [inner_ae (hv _) (hv _)]
  split_ifs with hij
  · exact hij ▸ he.unit _
  exact he.orth _ _ hij

lemma ball_integral (f : Field N) (x : E N) (r : ℝ) :
    (∫ z in closedBall (0:E N) r, f (x+z)) = ∫ y in closedBall x r, f y := by
  rw [← integral_indicator measurableSet_closedBall,← integral_indicator measurableSet_closedBall,
    ← integral_add_right_eq_self ((closedBall x r).indicator f) x]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Set.indicator,mem_closedBall,dist_zero_right,dist_eq_norm (x+z) x,
    add_sub_cancel_left,add_comm z x]

lemma paired (hm : MeasurableSet S) (hs : S ⊆ d.Ω) :
    Pairing d f (S.indicator (fun _ => 1)) = ∫ y in S, f y := by
  unfold Pairing
  have he : (fun y => f y * S.indicator (fun _ => (1:ℝ)) y) = S.indicator f := by
    ext y
    by_cases hy : y ∈ S <;> simp [hy]
  rw [he,setIntegral_indicator hm,inter_eq_right.mpr hs]

lemma Frame.bessel (he : Frame d e) (hd : Geometry d) (hs : closedBall x r ⊆ d.Ω) :
    (∑ i, (∫ z in closedBall (0:E N) r, e i (x+z))^2) ≤
      volume.real (closedBall (0:E N) r) := by
  obtain ⟨v,hv,hv'⟩ := he.rep hd
  let B := closedBall x r
  have hB : MeasurableSet B := measurableSet_closedBall
  have hfin : volume.restrict d.Ω B ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall x r).measure_lt_top.ne (Measure.restrict_le_self B)
  let a : H d := indicatorConstLp 2 hB hfin (1:ℝ)
  have ha : ⇑a =ᵐ[volume.restrict d.Ω] B.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have hi (i) : ‖⟪v i,a⟫‖^2 = (∫ z in closedBall (0:E N) r, e i (x+z))^2 := by
    rw [Real.norm_eq_abs,sq_abs,inner_ae (hv' i) ha,paired hB hs,ball_integral]
  have hb : ‖a‖^2 = volume.real (closedBall (0:E N) r) := by
    rw [← real_inner_self_eq_norm_sq,inner_ae ha ha,paired hB hs]
    calc
      _ = ∫ _ in B, (1:ℝ) := setIntegral_congr_fun hB (fun _ hx => indicator_of_mem hx _)
      _ = _ := by
        rw [show B = _ from rfl,← ball_integral]
        simp
  simpa only [hi,hb] using hv.sum_inner_products_le (s := Finset.univ) a

end Corner.Counting
