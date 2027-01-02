module
public import Resonant.Flatten.Chain

/-! Passage through the seam. The second derivative is identified off
a null hyperplane and identified distributionally on the whole ball. -/
@[expose] public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
variable {f H : Field N}

abbrev off (e : E N) (r : ℝ) : Opens (E N) :=
  ⟨ball 0 r ∩ {x | height e x ≠ 0},
    isOpen_ball.inter (isOpen_ne_fun (height e).continuous continuous_const)⟩

lemma off_ae (he : ‖e‖ = 1) (r) :
    ball (0 : E N) r =ᵐ[volume] (off e r : Set (E N)) := by
  filter_upwards [ae_off he] with x hx
  exact ⟨fun h => ⟨h,hx⟩,fun h => h.1⟩

lemma off_data (he : ‖e‖ = 1) (hf : IsEvenOn e r f)
    (hc : ContDiffOn ℝ 2 f (upper e r : Set (E N)))
    (h : ∀ x ∈ upper e r, Hess f x e e = H x) (hx : x ∈ off e r) :
    ContDiffAt ℝ 2 f x ∧ Hess f x e e = evenVal e H x := by
  rcases lt_or_gt_of_ne (show height e x ≠ 0 from hx.2) with h₁|h₁
  · have h₂ := (R_upper he x r).mpr ⟨hx.1,h₁⟩
    have h₃ := hc.contDiffAt ((upper e r).isOpen.mem_nhds h₂)
    refine ⟨(h₃.comp x (R e).contDiff.contDiffAt).congr_of_eventuallyEq (hf.germ hx.1).symm,?_⟩
    rw [← Hess_congr (hf.germ hx.1),Hess_R he h₃,h _ h₂]
    exact (congrArg H (paste_neg id (R e) h₁)).symm
  · have h₂ : x ∈ upper e r := ⟨hx.1,h₁⟩
    exact ⟨hc.contDiffAt ((upper e r).isOpen.mem_nhds h₂),(h _ h₂).trans (ev_pos _ h₁.le).symm⟩

lemma remove_seam (he : ‖e‖ = 1) (h₁ : ContinuousOn f (ball 0 r))
    (h₂ : ContDiffOn ℝ 1 f (off e r : Set (E N)))
    {G K : E N → E N →L[ℝ] ℝ} (hw : HasWeakFDerivOn volume (B N r) f G)
    (hK : ContinuousOn K (ball 0 r)) (heq : EqOn (fderiv ℝ f) K (off e r : Set (E N))) :
    ContDiffOn ℝ 1 f (ball 0 r) := by
  have h : G =ᵐ[volume.restrict (ball 0 r)] K := by
    rw [Measure.restrict_congr_set (off_ae he r)]
    exact ((hw.mono (show off e r ≤ B N r from inter_subset_left)).ae_eq
      h₂.hasWeakFDerivOn_fderiv).trans ((ae_restrict_mem (off e r).isOpen.measurableSet).mono
        fun _ hx => heq hx)
  exact (hw.congr_ae_deriv h).contDiffOn_succ (n := 0) h₁ (contDiffOn_zero.mpr hK)

lemma recover_c2 {u : W (B N r)} (he : ‖e‖ = 1)
    (hg : LocHalf (B N r) (preciseGrad u)) (hw : Twice u)
    (hf : IsEvenOn e r (precise u)) (ht : TangentC1 e r (precise u))
    (hc : ContDiffOn ℝ 2 (precise u) (upper e r : Set (E N)))
    (hH : ContinuousOn H (ball 0 r)) (h : ∀ x ∈ upper e r, Hess (precise u) x e e = H x) :
    ContDiffOn ℝ 2 (precise u) (ball 0 r) := by
  have h₁ := (precise_smooth hg).1
  obtain ⟨w,hp⟩ := hw e
  have hv : ⇑(W1p.value w) =ᵐ[volume.restrict (ball 0 r)] D (precise u) e := by
    refine (ae_precise w).trans ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    rw [D_grad]
    exact partial_precise hg hp hx
  have hm := (W1p.hasWeakFDerivOn w).congr_ae hv
  have hdata (x) (hx : x ∈ off e r) := off_data he hf hc h hx
  have hH' : ContinuousOn (evenVal e H) (ball 0 r) :=
    hH.comp (fold_lip he r).continuousOn fun _ hx => fold_ball e hx
  refine c2_of_normal h₁ ht he (remove_seam he ((c1_fderiv h₁).clm_apply continuousOn_const)
    ?_ hm (assemble_cont (mixed_cont he ht hH')) ?_)
  · exact fun x hx => (D_smooth (hdata x hx).1 e).contDiffWithinAt
  · exact fun x hx => assemble_eq (mixed_eq (hdata x hx).1 (hdata x hx).2)

end Corner.Flatten
