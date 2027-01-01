module
public import Resonant.Tube.Real

@[expose] public noncomputable section
namespace Corner.Tube
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N n : ℕ} {d : Data N} {x y z u e : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {I : Set ℝ} {ξ η : E n} {A : E n →ₗ[ℝ] E N}
  {Φ : E n → E N} {v : Model n}
open RefBuild
variable {Ψ : E N → E n} {W : Set (E n)}
variable {g : E N → ℝ≥0∞} {V : Set (E n)}
variable {f : Field N}
lemma ofReal_lintegral (hd : Geometry d) (T : Collar d) (hk : IsCompact K)
    (hs : K ⊆ d.surface) (hi : IsCompact I) (ht : ∀ t ∈ I, |t| < T.R)
    (hf : ContinuousOn f (d.tube K I)) :
    (∫⁻ x in d.tube K I, ENNReal.ofReal (f x)) =
      ∫⁻ z, ENNReal.ofReal (weighted d f z) ∂((area N).restrict K).prod (volume.restrict I) := by
  have hm := (compact_image hd hk hs hi).measurableSet
  have hg := ENNReal.measurable_ofReal.comp (indicator_meas hm hf)
  have hw := integrable_prod_on hd hk hs hi (weighted_cont hd hs hf)
  rw [MeasureTheory.lintegral_prod (fun z => ENNReal.ofReal (weighted d f z)) (ENNReal.measurable_ofReal.comp_aemeasurable hw.aemeasurable)]
  refine Eq.trans ?_ ((lintegral hd T hk.measurableSet hs hi.measurableSet ht hg).trans ?_)
  · refine setLIntegral_congr_fun hm fun x hx => ?_
    simp [hx]
  refine setLIntegral_congr_fun hk.measurableSet fun y hy =>
    setLIntegral_congr_fun hi.measurableSet fun t htt => ?_
  have hp : d.atR y t ∈ d.tube K I := ⟨y,hy,t,htt,rfl⟩
  simp [weighted,density,hp,ENNReal.ofReal_mul (jac_pos hd T (hs hy) (ht _ htt)).le]

theorem integral (hd : Geometry d) (T : Collar d) (hk : IsCompact K)
    (hs : K ⊆ d.surface) (hi : IsCompact I) (ht : ∀ t ∈ I, |t| < T.R)
    (hf : ContinuousOn f (d.tube K I)) :
    (∫ x in d.tube K I, f x) =
      ∫ y in K, (∫ t in I, jac d y t * f (d.atR y t)) ∂area N := by
  have := finite hd hs
  have hw := integrable_prod_on hd hk hs hi (weighted_cont hd hs hf)
  have h := hf.integrableOn_compact (μ := volume) (compact_image hd hk hs hi)
  refine Eq.trans ?_ (integral_prod _ hw)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part h,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hw,
    ofReal_lintegral hd T hk hs hi ht hf]
  have he := ofReal_lintegral hd T hk hs hi ht hf.neg
  simp only [weighted,Pi.neg_apply,mul_neg] at he ⊢
  rw [he]


end Corner.Tube
