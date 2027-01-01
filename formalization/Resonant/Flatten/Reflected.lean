module
public import Resonant.Flatten.Coefficients
public import Resonant.Physical.Tangency

/-! Continuity of the reflected principal coefficients and Lipschitz
bounds for their tangential derivatives. -/
@[expose] public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}

variable {T : E N → Form N} {V : Field N}

def mirror (e : E N) (T : E N → Form N) (x : E N) := twist e (T (R e x))

structure SmoothPatch (e : E N) (r : ℝ) (T : E N → Form N) (V : Field N) : Prop where
  unit : ‖e‖ = 1
  smooth : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 2 T x
  smoothV : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 1 V x
  seam : ∀ x ∈ ball 0 r, height e x = 0 → T x = mirror e T x
  symm : ∀ x ∈ ball 0 r, ∀ v w, T x v w = T x w v
  near : ∀ x ∈ ball 0 r, ‖T x - euclid N‖ ≤ 1/2

namespace SmoothPatch
variable (p : SmoothPatch e r T V)
include p

lemma mirror_smooth (x) (hx : x ∈ closedBall 0 r) : ContDiffAt ℝ 2 (mirror e T) x := by
  have h : R e x ∈ closedBall 0 r := by
    simpa only [mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map] using hx
  have hc : ContDiff ℝ 2 (twist e) := ContinuousLinearMap.contDiff (E := Form N) (F := Form N) _
  exact hc.contDiffAt.comp x
    ((p.smooth _ h).comp x (R e).contDiff.contDiffAt)

lemma reflected_lip : ∃ K, LipschitzOnWith K (reflected e T) (ball 0 r) := by
  obtain ⟨K,hK⟩ := lip_ball (f := T) (r := r) fun x hx => (p.smooth x hx).of_le (by decide)
  obtain ⟨L,hL⟩ := lip_ball (f := mirror e T) (r := r) fun x hx =>
    (p.mirror_smooth x hx).of_le (by decide)
  exact ⟨_,paste_lip hK hL p.seam⟩

lemma mass_lip : ∃ K, LipschitzOnWith K (V ∘ fold e) (ball 0 r) := by
  obtain ⟨K,hK⟩ := lip_ball p.smoothV
  exact ⟨_,hK.comp (fold_lip p.unit r) (fun _ hx => fold_ball e hx)⟩

lemma bounds : Elliptic.Bounds (B N r) (field e T) (V ∘ fold e) := by
  obtain ⟨K,hK⟩ := p.reflected_lip
  obtain ⟨L,hL⟩ := p.mass_lip
  refine bounds_of_lip hK hL ?_
  intro x hx
  rcases le_or_gt 0 (height e x) with h|h
  · rw [reflected,paste_pos _ _ h]
    exact near_bounds _ (p.near x hx)
  · rw [reflected,paste_neg _ _ h]
    obtain ⟨hl,hu⟩ := near_bounds _ (p.near _ ((R_ball e _ _).mpr hx))
    exact ⟨fun v => by simpa only [twist_apply,LinearIsometryEquiv.norm_map] using hl (R e v),
      fun v w => by simpa only [twist_apply,LinearIsometryEquiv.norm_map] using hu (R e v) (R e w)⟩

lemma symmetric : SymmetricOn (B N r) (field e T) := by
  intro x hx v w
  rw [op_field]
  rcases le_or_gt 0 (height e x) with h|h
  · rw [reflected,paste_pos _ _ h]
    exact p.symm x hx v w
  · rw [reflected,paste_neg _ _ h,twist_apply,twist_apply]
    exact p.symm _ ((R_ball e _ _).mpr hx) _ _

lemma seam_derivative (hv : height e v = 0) (x) (hx : x ∈ ball 0 r) (hz : height e x = 0) :
    fderiv ℝ T x v = fderiv ℝ (mirror e T) x v := by
  have ht : Tendsto (fun t : ℝ => x+t • v) (𝓝 0) (𝓝 x) := Physical.shift_limit x v
  have h : (fun t : ℝ => T (x+t • v)) =ᶠ[𝓝 0] fun t => mirror e T (x+t • v) := by
    filter_upwards [ht (isOpen_ball.mem_nhds hx)] with t h
    exact p.seam _ h (by rw [map_add,map_smul,hz,hv,smul_zero,add_zero])
  have h₁ := ((p.smooth _ (ball_subset_closedBall hx)).differentiableAt (by decide)).hasFDerivAt
  have h₂ := ((p.mirror_smooth _ (ball_subset_closedBall hx)).differentiableAt (by decide)).hasFDerivAt
  exact (h₁.hasLineDerivAt v).lineDeriv.symm.trans
    (h.deriv_eq.trans (h₂.hasLineDerivAt v).lineDeriv)

lemma direction (hv : height e v = 0) :
    ∃ D, RegularDirection (B N r) (field e T) v D := by
  let F (x : E N) := fderiv ℝ T x v
  let G (x : E N) := fderiv ℝ (mirror e T) x v
  have hl {H : E N → Form N} (h : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 2 H x) :
      ∃ K, LipschitzOnWith K (fun x => fderiv ℝ H x v) (ball 0 r) :=
    lip_ball fun x hx =>
      ((h x hx).fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)).clm_apply contDiffAt_const
  obtain ⟨K,hK⟩ := hl p.smooth
  obtain ⟨L,hL⟩ := hl p.mirror_smooth
  refine ⟨paste e F G,⟨?_,⟨_,paste_lip hK hL (p.seam_derivative hv)⟩⟩⟩
  intro x hx
  rw [op_field]
  exact paste_line hv
    (((p.smooth _ (ball_subset_closedBall hx)).differentiableAt (by decide)).hasFDerivAt.hasLineDerivAt v)
    (((p.mirror_smooth _ (ball_subset_closedBall hx)).differentiableAt (by decide)).hasFDerivAt.hasLineDerivAt v)

end SmoothPatch
end Corner.Flatten
