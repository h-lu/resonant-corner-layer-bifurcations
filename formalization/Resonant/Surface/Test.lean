module
public import Resonant.Surface.Divergence

@[expose] public noncomputable section
namespace Corner.Surface
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r s t a b c h C K ε δ : ℝ} {i j m : ℕ}

lemma slab_zero (hs : 0 < s) (hη : ContinuousOn η (slab s))
    (he : ∀ χ : Line, ContDiff ℝ ∞ χ → tsupport χ ⊆ Ioo (-s) s →
      (∫ t in slab s, χ t * η t) = 0) : η 0 = 0 := by
  have hc := hη.mono (show Ioo (-s) s ⊆ slab s from Ioo_subset_Icc_self)
  have hl : LocallyIntegrableOn η (Ioo (-s) s) volume :=
    (hη.integrableOn_compact isCompact_Icc).locallyIntegrableOn.mono_set Ioo_subset_Icc_self
  have hz : ∀ᵐ t ∂volume, t ∈ Ioo (-s) s → η t = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl
    intro χ hχ _ ht
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := slab s) _]
    · exact he χ hχ ht
    intro t hr
    rw [image_eq_zero_of_notMem_tsupport (fun h => hr (Ioo_subset_Icc_self (ht h))),zero_smul]
  have hm : EqOn η 0 (Ioo (-s) s) := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ isOpen_Ioo hc continuousOn_const
    filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hz] with t ht hh
    exact hh ht
  exact hm (show (0:ℝ) ∈ Ioo (-s) s from ⟨neg_neg_of_pos hs,hs⟩)

def slice (d : Data N) (D : Set (E N)) (f : Field N) (t : ℝ) :=
  ∫ y in D, Tube.weighted d f (y,t) ∂area N

lemma slice_cont (hd : Geometry d) (hD : Label d D) (hf : ContinuousOn f (d.tube D (slab s))) :
    ContinuousOn (slice d D f) (slab s) := by
  have hk := Locality.label_compact hd hD
  have := Tube.finite hd hD.1
  have hu := Tube.weighted_cont hd hD.1 hf
  obtain ⟨C,hC⟩ := (hk.prod isCompact_Icc).exists_bound_of_continuousOn hu
  apply continuousOn_of_dominated (F := fun t y => Tube.weighted d f (y,t)) (bound := fun _ => C)
  · intro t ht
    exact (show ContinuousOn (fun y => Tube.weighted d f (y,t)) D from
      hu.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy => ⟨hy,ht⟩).aestronglyMeasurable
        hk.measurableSet
  · intro t ht
    exact (ae_restrict_mem hk.measurableSet).mono fun y hy => hC _ ⟨hy,ht⟩
  · exact integrable_const _
  exact (ae_restrict_mem hk.measurableSet).mono fun y hy =>
    hu.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht => ⟨hy,ht⟩

lemma slice_at_zero (d : Data N) (D : Set (E N)) (f : Field N) :
    slice d D f 0 = ∫ y in D, f y ∂area N := by
  simp [slice,Tube.weighted,Tube.jac_zero,Data.atR]

end Corner.Surface
