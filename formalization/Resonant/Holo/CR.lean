module
public import Resonant.Holo.Partial
public import Resonant.Mixed.Trace
@[expose] public noncomputable section
namespace Corner.Holo
open Set Filter Topology Metric Complex
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 320000
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {x : X} {z : ℂ} {s : Set X} {f : X × ℂ → V}

lemma d_right (h : DifferentiableAt ℝ f (x,z)) (w : ℂ) :
    fderiv ℝ (fun a => f (x,a)) z w = fderiv ℝ f (x,z) (0,w) :=
  DFunLike.congr_fun (h.hasFDerivAt.comp z
    ((hasFDerivAt_const x z).prodMk (hasFDerivAt_id z))).fderiv w

lemma d_cross (h : ContDiffAt ℝ ∞ f (x,z)) (v : X) (w : ℂ) :
    fderiv ℝ (fun a => fderiv ℝ f (x,a) (v,0)) z w =
      fderiv ℝ (fun u => fderiv ℝ f (u,z) (0,w)) x v := by
  have h₁ := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hl := (ContinuousLinearMap.apply ℝ V (v,(0:ℂ))).hasFDerivAt.comp _
    (h₁.hasFDerivAt.comp z ((hasFDerivAt_const x z).prodMk (hasFDerivAt_id z)))
  have hr := (ContinuousLinearMap.apply ℝ V ((0:X),w)).hasFDerivAt.comp _
    (h₁.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const z x)))
  refine (DFunLike.congr_fun hl.fderiv w).trans (Eq.trans ?_ (DFunLike.congr_fun hr.fderiv v).symm)
  exact h.isSymmSndFDerivAt (by simp) (0,w) (v,0)

lemma cr_step (hu : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hs : ∀ u ∈ s, ContDiffAt ℝ ∞ f (u,z))
    (hd : ∀ u ∈ s, DifferentiableAt ℂ (fun a => f (u,a)) z) (v : X) :
    DifferentiableAt ℂ (fun a => left f (x,a) v) z := by
  have h := hs x hx
  have hh := h.fderiv_right (m := ∞) (by simp)
  let g := fun w : ℂ => fun u : X => fderiv ℝ f (u,z) (0,w)
  have hg (w : ℂ) : DifferentiableAt ℝ (g w) x :=
    ((hh.differentiableAt (by simp)).comp x
      (f := fun t => (t,z)) (by fun_prop)).clm_apply (differentiableAt_const _)
  have he : EqOn (g I) (I • g 1) s := by
    intro u hu'
    have ha := (differentiableAt_complex_iff_differentiableAt_real.mp (hd u hu')).2
    rw [d_right ((hs u hu').differentiableAt (by simp)),
      d_right ((hs u hu').differentiableAt (by simp))] at ha
    exact ha
  have he' := Mixed.diff_on hu he hx (hg I) ((hg 1).const_smul I)
  rw [fderiv_const_smul (hg 1)] at he'
  have hl : (fun a => left f (x,a) v) =ᶠ[𝓝 z] fun a => fderiv ℝ f (x,a) (v,0) := by
    have hc : ContinuousAt (fun a => (x,a)) z := by fun_prop
    filter_upwards [hc.eventually ((h.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp))]
      with a ha
    rw [left_eq (ha.differentiableAt one_ne_zero)]
    rfl
  apply DifferentiableAt.congr_of_eventuallyEq _ hl
  refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨?_,?_⟩
  · exact ((hh.differentiableAt (by simp)).comp z
      (f := fun a => (x,a)) (by fun_prop)).clm_apply (differentiableAt_const _)
  · rw [d_cross h,d_cross h]
    exact DFunLike.congr_fun he' v


end Corner.Holo
