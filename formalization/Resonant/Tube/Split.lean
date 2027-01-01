module
public import Resonant.Tube.Measure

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

def density (d : Data N) (g : E N → ℝ≥0∞) (y : E N) (s : ℝ) :=
  ENNReal.ofReal (jac d y s) * g (d.atR y s)

def weight (d : Data N) (Φ : E n → E N) (g : E N → ℝ≥0∞) (p : ℝ × E n) :=
  ENNReal.ofReal (fderiv ℝ Φ p.2).normDet * density d g (Φ p.2) p.1

lemma weight_meas (hd : Geometry d) (hg : Measurable g)
    (hW : ∀ ξ ∈ W, OnSurface d Φ ξ) (hm : MeasurableSet W) (hi : MeasurableSet I) :
    AEMeasurable (weight d Φ g) (volume.restrict (I ×ˢ W)) := by
  have hπ : ContinuousOn (fun p : ℝ × E n => (Φ p.2,p.1)) (I ×ˢ W) :=
    fun p hp => (((hW p.2 hp.2).reg.continuousAt.comp continuousAt_snd).prodMk
      continuousAt_fst).continuousWithinAt
  have hu : ContinuousOn (fun p : ℝ × E n => d.atR (Φ p.2) p.1) (I ×ˢ W) :=
    fun p hp => (atR_smooth hd (hW _ hp.2).mem p.1).continuousAt.comp_continuousWithinAt
      (f := fun p : ℝ × E n => (Φ p.2,p.1)) (hπ p hp)
  have hj : ContinuousOn (fun p : ℝ × E n => jac d (Φ p.2) p.1) (I ×ˢ W) :=
    fun p hp => (jac_contAt hd (hW _ hp.2).mem p.1).comp_continuousWithinAt
      (f := fun p : ℝ × E n => (Φ p.2,p.1)) (hπ p hp)
  exact (ENNReal.measurable_ofReal.comp (ContinuousLinearMap.continuous_normDet.measurable.comp
    ((measurable_fderiv ℝ Φ).comp measurable_snd))).aemeasurable.mul
      ((ENNReal.measurable_ofReal.comp_aemeasurable (hj.aemeasurable (hi.prod hm))).mul
        (hg.comp_aemeasurable (hu.aemeasurable (hi.prod hm))))

lemma split (hd : Geometry d) (hg : Measurable g)
    (hW : ∀ ξ ∈ W, OnSurface d Φ ξ) (hm : MeasurableSet W) (hi : MeasurableSet I) :
    (∫⁻ p in I ×ˢ W, weight d Φ g p) = ∫⁻ ξ in W,
      ENNReal.ofReal (fderiv ℝ Φ ξ).normDet * ∫⁻ s in I, density d g (Φ ξ) s := by
  rw [Measure.volume_eq_prod,setLIntegral_prod_symm _ (weight_meas hd hg hW hm hi)]
  exact lintegral_congr fun ξ => lintegral_const_mul' (μ := volume.restrict I)
    (ENNReal.ofReal (fderiv ℝ Φ ξ).normDet) (density d g (Φ ξ)) ENNReal.ofReal_lt_top.ne

lemma transfer (hd : Geometry d) (T : Collar d) (hg : Measurable g)
    (hW : ∀ ξ ∈ W, OnSurface d Φ ξ) (hm : MeasurableSet W) (hi : MeasurableSet I)
    (ht : ∀ t ∈ I, |t| < T.R)
    (hn : Module.finrank ℝ (Model n) = Module.finrank ℝ (E N)) :
    (∫⁻ v in box I W, ENNReal.ofReal (fderiv ℝ (lift d Φ) v).normDet * g (lift d Φ v)) =
      ∫⁻ ξ in W, ENNReal.ofReal (fderiv ℝ Φ ξ).normDet * ∫⁻ s in I, density d g (Φ ξ) s := by
  rw [set_box,← split hd hg hW hm hi]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (hi.prod hm)] with p hp
  let w : Model n := WithLp.toLp 2 p
  have hw := hW w.snd hp.2
  rw [hw.normDet (v := w) hd hn,abs_of_pos (jac_pos hd T hw.mem (ht w.fst hp.1)),
    ENNReal.ofReal_mul (jac_pos hd T hw.mem (ht w.fst hp.1)).le,mul_assoc,mul_left_comm]
  rfl


end Corner.Tube
