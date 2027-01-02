module
public import Resonant.Physical.Space
public import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
public import TauCeti.MeasureTheory.Function.Lp.Norm

@[expose] public noncomputable section
namespace Corner.Counting
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {A R K c a t : ℝ} {u z : E N} {S D : Set (E N)} {U : Family N}
    {f g φ : Field N} {n : ℕ}

open Physical TauCeti

lemma shift_le (hd : Geometry d) (hD : IsCompact D) (hu : D ⊆ d.Ω)
    (hs : ∀ x ∈ D, closedBall x r ⊆ d.Ω) (hz : z ∈ closedBall 0 r)
    (hf : ClassicalField d f) :
    (∫ x in D, (f (x+z)-f x)^2) ≤ r^2 * ∫ x in d.Ω, ‖gradient f x‖^2 := by
  obtain ⟨w,hw⟩ := classical hd (f := f) fun x hx => (hf.1 x hx).of_le (by decide)
  have hzr : ‖z‖ ≤ r := by simpa using mem_closedBall.mp hz
  have hseg (x) (hx : x ∈ D) (t) (ht : t ∈ Icc (0:ℝ) 1) : x + t • z ∈ d.Ω := by
    apply hs _ hx
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans hzr
  have hshift (x) (hx : x ∈ D) : x+z ∈ d.Ω := by
    simpa using hseg _ hx 1 (right_mem_Icc.mpr zero_le_one)
  let g x := f (x+z)-f x
  have eq : (fun x => W1p.value w (x+z)-W1p.value w x) =ᵐ[volume.restrict D] g := by
    have he := (ae_restrict_iff' hd.isOpen.measurableSet).mp hw.1
    have ha := (measurePreserving_add_right (volume : Measure (E N)) z).quasiMeasurePreserving.tendsto_ae
    filter_upwards [ae_restrict_mem hD.measurableSet,ae_restrict_of_ae he,
      ae_restrict_of_ae (ha.eventually he)] with x hx hl hr
    exact congrArg₂ (· - ·) (hr (hshift x hx)) (hl (hu hx))
  have hb := (W1p.eLpNorm_value_comp_add_sub_le (by norm_num) w z hD
    (T := d.Ω) (Subset.refl _) hseg).trans (W1p.eLpNorm_inner_gradient_le z w)
  rw [eLpNorm_congr_ae eq] at hb
  have hg : MemLp g 2 (volume.restrict D) := by
    exact hb.trans_lt (by finiteness)
  have hm : ‖hg.toLp g‖ ≤ ‖z‖ * ‖W1p.gradient w‖ := by
    rw [Lp.norm_toLp]
    simpa using ENNReal.toReal_mono (by finiteness) hb
  calc
    _ = ‖hg.toLp g‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx,Real.norm_eq_abs,sq_abs]
    _ ≤ (r*‖W1p.gradient w‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hm.trans
        (mul_le_mul_of_nonneg_right hzr (norm_nonneg _))) _
    _ = _ := by
      rw [mul_pow,← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hw.2] with x hx
      rw [hx]
      rfl

end Corner.Counting
