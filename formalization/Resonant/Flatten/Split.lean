module
public import Resonant.Flatten.Glue

/-! Exact change of variables between the two half-balls. The equator
is null, including when estimating the two components of the Sobolev jet. -/
@[expose] public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}

lemma halves (he : ‖e‖ = 1) (r : ℝ) :
    ball (0 : E N) r =ᵐ[volume] ((upper e r : Set (E N)) ∪ (lower e r : Set (E N))) := by
  filter_upwards [ae_off he] with x hx
  constructor
  · intro h
    rcases lt_or_gt_of_ne hx with h'|h'
    · exact Or.inr ⟨h,h'⟩
    · exact Or.inl ⟨h,h'⟩
  · rintro (h|h) <;> exact h.1

lemma disjoint_halves (e : E N) (r) :
    Disjoint (upper e r : Set (E N)) (lower e r : Set (E N)) :=
  disjoint_left.mpr fun x h k => lt_asymm (show 0 < height e x from h.2) k.2

lemma preserve_R (he : ‖e‖ = 1) (r : ℝ) :
    MeasurePreserving (R e) (volume.restrict (upper e r : Set (E N)))
      (volume.restrict (lower e r : Set (E N))) := by
  have h := (R e).measurePreserving.restrict_preimage (lower e r).isOpen.measurableSet
  rwa [show R e ⁻¹' (lower e r : Set (E N)) = upper e r from Set.ext fun x => R_lower he x r] at h

lemma preserve_R' (he : ‖e‖ = 1) (r : ℝ) :
    MeasurePreserving (R e) (volume.restrict (lower e r : Set (E N)))
      (volume.restrict (upper e r : Set (E N))) := by
  have h := (R e).measurePreserving.restrict_preimage (upper e r).isOpen.measurableSet
  rwa [show R e ⁻¹' (upper e r : Set (E N)) = lower e r from Set.ext fun x => R_upper he x r] at h

lemma split_int (he : ‖e‖ = 1) {f : Field N} (hi : IntegrableOn f (ball 0 r)) :
    (∫ x in ball 0 r, f x) = ∫ x in (upper e r : Set (E N)), f x + f (R e x) := by
  have ha : IntegrableOn f (upper e r : Set (E N)) := hi.mono_set inter_subset_left
  have hb : IntegrableOn f (lower e r : Set (E N)) := hi.mono_set inter_subset_left
  have hm := (R e).toHomeomorph.measurableEmbedding
  have hc : Integrable (fun x => f (R e x)) (volume.restrict (upper e r : Set (E N))) :=
    (preserve_R he r).integrable_comp_of_integrable hb
  rw [Measure.restrict_congr_set (halves he r),
      setIntegral_union (disjoint_halves e r) (lower e r).isOpen.measurableSet ha hb,
      integral_add ha hc,
      (preserve_R he r).integral_comp hm]

def evenVal (e : E N) (u : Field N) := u ∘ fold e
def evenGrad (e : E N) (g : E N → E N) := paste e g (fun x => R e (g (R e x)))

lemma ev_pos (u : Field N) (hx : 0 ≤ height e x) : evenVal e u x = u x :=
  congrArg u (paste_pos id (R e) hx)
lemma ev_R (he : ‖e‖ = 1) (u : Field N) (x) : evenVal e u (R e x) = evenVal e u x :=
  congrArg u (fold_even he x)
lemma grad_pos (g : E N → E N) (hx : 0 ≤ height e x) : evenGrad e g x = g x :=
  paste_pos _ _ hx
lemma grad_R (he : ‖e‖ = 1) (g : E N → E N) (hx : 0 < height e x) :
    evenGrad e g (R e x) = R e (g x) := by
  rw [evenGrad,paste_neg _ _ (show height e (R e x) < 0 by rw [height_R he]; exact neg_lt_zero.mpr hx),
    reflect_twice]


lemma mem_val (he : ‖e‖ = 1) (u : W (upper e r)) :
    MemLp (evenVal e (W1p.value u)) 2 (volume.restrict (ball 0 r)) := by
  rw [Measure.restrict_congr_set (halves he r),
      Measure.restrict_union (disjoint_halves e r) (lower e r).isOpen.measurableSet]
  apply MemLp.add_measure
  · apply (Lp.memLp (W1p.value u)).ae_eq
    filter_upwards [ae_restrict_mem (upper e r).isOpen.measurableSet] with x hx
    exact (ev_pos _ (show 0 < height e x from hx.2).le).symm
  · apply ((Lp.memLp (W1p.value u)).comp_measurePreserving (preserve_R' he r)).ae_eq
    filter_upwards [ae_restrict_mem (lower e r).isOpen.measurableSet] with x hx
    exact (congrArg (W1p.value u) (paste_neg id (R e) (show height e x < 0 from hx.2))).symm

lemma mem_grad (he : ‖e‖ = 1) (u : W (upper e r)) :
    MemLp (evenGrad e (W1p.gradient u)) 2 (volume.restrict (ball 0 r)) := by
  rw [Measure.restrict_congr_set (halves he r),
      Measure.restrict_union (disjoint_halves e r) (lower e r).isOpen.measurableSet]
  apply MemLp.add_measure
  · apply (Lp.memLp (W1p.gradient u)).ae_eq
    filter_upwards [ae_restrict_mem (upper e r).isOpen.measurableSet] with x hx
    exact (grad_pos _ (show 0 < height e x from hx.2).le).symm
  · apply (((Lp.memLp (W1p.gradient u)).comp_measurePreserving (preserve_R' he r)).continuousLinearMap_comp
      (R e).toContinuousLinearEquiv.toContinuousLinearMap).ae_eq
    filter_upwards [ae_restrict_mem (lower e r).isOpen.measurableSet] with x hx
    exact (paste_neg (W1p.gradient u) (fun y => R e (W1p.gradient u (R e y)))
      (show height e x < 0 from hx.2)).symm

end Corner.Flatten
