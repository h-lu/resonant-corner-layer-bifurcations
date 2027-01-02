module
public import Resonant.Flatten.Recover

/-! All regularity estimates on a concentric smaller ball. There is no
constraint on the outer spherical boundary in the weak half-equation. -/
public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
open TauCeti.MeasureTheory
variable {s : ℝ} {V f : Field N} {T : E N → Form N}

lemma smaller (hs : s < r) : closure (ball (0 : E N) s) ⊆ ball 0 r :=
  closure_ball_subset_closedBall.trans (closedBall_subset_ball hs)

lemma upper_le (e : E N) (hs : s ≤ r) : upper e s ≤ upper e r :=
  inter_subset_inter (ball_subset_ball hs) Subset.rfl

lemma even_precise (he : ‖e‖ = 1) {w : W (B N r)}
    (hc : ContinuousOn (precise w) (ball 0 r))
    (hv : ⇑(W1p.value w) =ᵐ[volume.restrict (ball 0 r)] evenVal e f) :
    IsEvenOn e r (precise w) := by
  have hm := (R e).measurePreserving.restrict_preimage
    (isOpen_ball (x := (0 : E N)) (ε := r)).measurableSet
  rw [show R e ⁻¹' ball 0 r = ball 0 r from Set.ext fun x => R_ball e x r] at hm
  have h := hm.quasiMeasurePreserving.ae_eq_comp ((ae_precise w).symm.trans hv)
  have h' : ⇑(W1p.value w) =ᵐ[volume.restrict (ball 0 r)] precise w ∘ R e := by
    filter_upwards [hv,h] with x hx hy
    rw [hx,hy,Function.comp_apply,ev_R he]
  exact (eqOn_preciseRepresentative_of_continuousOn isOpen_ball
    (W1p.hasWeakFDerivOn w).locallyIntegrableOn h'
    (hc.comp (R e).continuous.continuousOn fun x hx => (R_ball e x r).mpr hx)).symm

lemma upper_precise {w : W (B N s)} {g : Field N} (hs : s ≤ r)
    (hv : ⇑(W1p.value w) =ᵐ[volume.restrict (ball 0 s)] evenVal e f)
    (hg : f =ᵐ[volume.restrict (upper e r : Set (E N))] g)
    (hc : ContinuousOn g (upper e r : Set (E N))) :
    EqOn (precise w) g (upper e s : Set (E N)) := by
  have hb : (upper e s : Set (E N)) ⊆ ball 0 s := inter_subset_left
  have hu : (upper e s : Set (E N)) ⊆ upper e r := upper_le e hs
  apply eqOn_preciseRepresentative_of_continuousOn (upper e s).isOpen
    ((W1p.hasWeakFDerivOn w).locallyIntegrableOn.mono_set hb) _ (hc.mono hu)
  filter_upwards [hv.filter_mono (ae_mono (Measure.restrict_mono hb le_rfl)),
    hg.filter_mono (ae_mono (Measure.restrict_mono hu le_rfl)),
    ae_restrict_mem (upper e s).isOpen.measurableSet] with x ha hb hx
  exact ha.trans ((ev_pos _ (show 0 < height e x from hx.2).le).trans hb)

lemma SmoothPatch.on_smaller (p : SmoothPatch e r T V) (hs : s ≤ r) : SmoothPatch e s T V :=
  ⟨p.unit,fun _ hx => p.smooth _ (closedBall_subset_closedBall hs hx),
    fun _ hx => p.smoothV _ (closedBall_subset_closedBall hs hx),
    fun _ hx => p.seam _ (ball_subset_ball hs hx),
    fun _ hx => p.symm _ (ball_subset_ball hs hx),
    fun _ hx => p.near _ (ball_subset_ball hs hx)⟩

lemma gradient_half (hN : 0 < N) (p : SmoothPatch e r T V) {w : W (B N r)}
    (hw : Equation (field e T) (V ∘ fold e) w) :
    LocHalf (B N r) (preciseGrad w) := by
  cases N with
  | zero => exact (Nat.lt_irrefl 0 hN).elim
  | succ n => exact holder_grad p.bounds hw

lemma regular_reflection (hN : 0 < N) (p : SmoothPatch e r T V) {u : W (upper e r)}
    (hu : HalfEquation T V u) (hs : s < r)
    (ha : ⇑(W1p.value u) =ᵐ[volume.restrict (upper e r : Set (E N))] f)
    (hc : ContinuousOn f (upper e r : Set (E N))) :
    ∃ w : W (B N s), Twice w ∧ LocHalf (B N s) (preciseGrad w) ∧
      TangentC1 e s (precise w) ∧ IsEvenOn e s (precise w) ∧
      EqOn (precise w) f (upper e s : Set (E N)) := by
  obtain ⟨z,hz⟩ := even_ext p.unit u
  have he := even_equation p hu hz
  have hb := ball_le (N := N) hs.le
  let w := W1p.restrictL hb z
  have hw : Twice w := twice (B := B N s) p.bounds he isBounded_ball.isCompact_closure (smaller hs)
  have hw' := he.mono hb
  have q := p.on_smaller hs.le
  have hg := gradient_half hN q hw'
  have ha' : ⇑(W1p.value w) =ᵐ[volume.restrict (ball 0 s)] evenVal e (W1p.value u) :=
    (W1p.value_restrictL_ae hb z).trans
      (hz.val.filter_mono (ae_mono (Measure.restrict_mono (ball_subset_ball hs.le) le_rfl)))
  refine ⟨w,hw,hg,?_,even_precise p.unit (precise_smooth hg).1.continuousOn ha',
    upper_precise hs.le ha' ha hc⟩
  intro v hv
  obtain ⟨D',hD⟩ := q.direction hv
  obtain ⟨K,hK⟩ := q.mass_lip
  exact (tangent_c1 hN q.bounds q.symmetric (LocHalf.of_lip hK) hw hw' hD).congr
    (fun x _ => D_grad _ _ _)

end Corner.Flatten
