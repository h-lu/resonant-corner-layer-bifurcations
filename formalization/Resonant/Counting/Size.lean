module
public import Resonant.Counting.Shift
public import Resonant.Counting.Mean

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

def error (f : Field N) (r : ℝ) (x : E N) :=
  ∫ z in closedBall (0:E N) r, (f (x+z)-f x)^2

lemma error_estimate (hd : Geometry d) (hD : IsCompact D) (hu : D ⊆ d.Ω)
    (hs : ∀ x ∈ D, closedBall x r ⊆ d.Ω) (hf : ClassicalField d f)
    (he : r^2 * (∫ x in d.Ω, ‖gradient f x‖^2) ≤ 1/8) :
    IntegrableOn (error f r) D ∧
      (∫ x in D, error f r x) ≤ volume.real (closedBall (0:E N) r) / 8 := by
  let S := closedBall (0:E N) r
  let g (x z : E N) := (f (x+z)-f x)^2
  have hi : Integrable (Function.uncurry g) ((volume.restrict D).prod (volume.restrict S)) := by
    have hc : ContinuousOn (Function.uncurry g) (D ×ˢ S) := by
      rintro ⟨x,z⟩ ⟨hx,hz⟩
      have hz' : x+z ∈ closedBall x r := by simpa [mem_closedBall,dist_eq_norm,S] using hz
      have hp := (hf.1 _ (subset_closure (hs x hx hz'))).continuousAt
      have hq := (hf.1 _ (subset_closure (hu hx))).continuousAt
      exact (((hp.comp (f := fun p : E N × E N => p.1+p.2) (continuousAt_fst.add continuousAt_snd)).sub
        (hq.comp (f := fun p : E N × E N => p.1) continuousAt_fst)).pow 2).continuousWithinAt
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact (hD.prod (isCompact_closedBall _ _))
  refine ⟨hi.integral_prod_left,?_⟩
  unfold error
  rw [integral_integral_swap hi]
  have hk : IntegrableOn (fun _ => (1:ℝ)/8) S volume :=
    integrableOn_const (isCompact_closedBall ..).measure_lt_top.ne
  refine (setIntegral_mono_on hi.integral_prod_right hk measurableSet_closedBall
    (fun z hz => (shift_le hd hD hu hs hz hf).trans he)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul]
  ring

lemma Frame.size (hE : Frame d e) (hd : Geometry d) (hD : IsCompact D)
    (hu : D ⊆ d.Ω) (hr : 0 < r) (hs : ∀ x ∈ D, closedBall x r ⊆ d.Ω)
    (hm : ∀ i, 1/2 ≤ ∫ x in D, e i x ^ 2)
    (he : ∀ i, r^2 * (∫ x in d.Ω, ‖gradient (e i) x‖^2) ≤ 1/8) :
    n * volume.real (closedBall (0:E N) r) ≤ 8 * volume.real D := by
  let v := volume.real (closedBall (0:E N) r)
  have hI (i) (_ : i ∈ Finset.univ) : Integrable (fun x => e i x ^ 2) (volume.restrict D) :=
    ContinuousOn.integrableOn_compact hD (fun x hx =>
      (((hE.reg i).1 _ (subset_closure (hu hx))).continuousAt.pow 2).continuousWithinAt)
  have hb (i) := error_estimate hd hD hu hs (hE.reg i) (he i)
  have hJ (i) (_ : i ∈ Finset.univ) : Integrable (error (e i) r) (volume.restrict D) := (hb i).1
  have hK : IntegrableOn (fun _ => (2:ℝ)) D volume := integrableOn_const hD.measure_lt_top.ne
  have hU : Integrable (fun x => 2 * (∑ i, error (e i) r x)) (volume.restrict D) :=
    (integrable_finsetSum _ hJ).const_mul _
  have hV : Integrable (fun x => v * (∑ i, e i x ^ 2)) (volume.restrict D) :=
    (integrable_finsetSum _ hI).const_mul _
  have hT : Integrable (fun x => 2 * (∑ i, error (e i) r x) + 2) (volume.restrict D) :=
    hU.add hK
  have ht := setIntegral_mono_on hV hT hD.measurableSet
    (fun x hx => hE.at_center hd hr (hs _ hx))
  rw [integral_const_mul,integral_finsetSum _ hI,integral_add hU hK,integral_const_mul,
    integral_finsetSum _ hJ,setIntegral_const,smul_eq_mul] at ht
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm i)
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hb i).2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁ h₂
  have hv : 0 ≤ v := measureReal_nonneg
  unfold v at *
  linarith only [mul_le_mul_of_nonneg_left h₁ hv,h₂,ht]

end Corner.Counting
