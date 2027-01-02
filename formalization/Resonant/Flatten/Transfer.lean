module
public import Resonant.Flatten.Tests
public import Resonant.Physical.Interior
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables

/-! Testing a physical weak solution and changing variables to the
upper half-ball. The pullback is bounded on the original Sobolev space. -/
public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
variable {s : ℝ} {V f : Field N} {Ω : Set (E N)} {F Φ : E N → E N}
open TauCeti.PDE TauCeti.MeasureTheory
variable {O : Opens (E N)} {u : W O} {φ ψ : Field N}

lemma physical_test
    (hu : ∀ w : W O, energyFormH1 (fun _ => 1) 0 V u w = 0)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    (∫ y in (O : Set (E N)), term (fun _ => euclid N) V (W1p.value u) (W1p.gradient u) ψ y) = 0 := by
  obtain ⟨w,hv,hg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (p := 2) (mu := volume) (Omega := O) hψ.contDiffOn
    (hψ.continuous.memLp_of_hasCompactSupport hc) (hc.memLp_gradient hψ)
  have h := hu w
  rw [energyFormH1_def] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [hv,hg] with y ha hb
  simp [term,ha,hb,euclid]
  change ⟪gradient ψ y,W1p.gradient u y⟫ = _
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct]
  simp

lemma term_zero (V f : Field N) (g : E N → E N) (h : ψ =ᶠ[𝓝 y] 0) :
    term (fun _ => euclid N) V f g ψ y = 0 := by
  have hg : gradient ψ y = 0 := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_gradient_left,h.fderiv_eq]
    simp
  simp [term,hg,h.eq_of_nhds]

namespace Chart
variable (c : Chart (O : Set (E N)) e r F Φ)
include c

lemma pull (u : W O) : ∃ z : W (upper e r),
    ⇑(W1p.value z) =ᵐ[volume.restrict (upper e r : Set (E N))] (W1p.value u ∘ Φ) ∧
    ⇑(W1p.gradient z) =ᵐ[volume.restrict (upper e r : Set (E N))]
      (fun x => (fderiv ℝ Φ x).adjoint (W1p.gradient u (Φ x))) ∧
    ⇑(W1p.value z) =ᵐ[volume.restrict (upper e r : Set (E N))] (precise u ∘ Φ) := by
  have hc : ContinuousOn (fderiv ℝ Φ) (closedBall 0 r) :=
    fun x hx => ((c.reverse x hx).fderiv_right
      (by decide : (0:ℕ∞ω)+1 ≤ 3)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  have hL (x) (hx : x ∈ upper e r) : ‖fderiv ℝ Φ x‖ ≤ M := hM _ (ball_subset_closedBall hx.1)
  have hd (x) (hx : x ∈ upper e r) : 1/2 ≤ |(fderiv ℝ Φ x).det| := c.det _ (ball_subset_closedBall hx.1)
  have hΦ : DifferentiableOn ℝ Φ (upper e r : Set (E N)) :=
    fun _ hx => (c.Φ_diff hx.1).differentiableWithinAt
  have hinj : InjOn Φ (upper e r : Set (E N)) := c.inj.mono inter_subset_left
  have hm : MapsTo Φ (upper e r : Set (E N)) (O : Set (E N)) := c.maps
  have hp : (0:ℝ) < 1/2 := by norm_num
  have hv := W1p.value_compL_ae Φ (by norm_num) hΦ hinj hm hL hp hd u
  refine ⟨_,hv,W1p.gradient_compL_ae Φ (by norm_num) hΦ hinj hm hL hp hd u,hv.trans ?_⟩
  exact ae_comp_of_map_absolutelyContinuous
    (hΦ.continuousOn.aemeasurable (upper e r).isOpen.measurableSet)
    (Measure.absolutelyContinuous_of_le_smul
      (map_restrict_le_smul_restrict_of_differentiableOn volume (upper e r).isOpen hΦ hinj hm hp hd))
    (ae_precise u)

lemma half_transfer
    (hu : ∀ w : W O, energyFormH1 (fun _ => 1) 0 V u w = 0) :
    ∃ z : W (upper e r), HalfEquation (tensor F Φ) (mass Φ V) z ∧
      ⇑(W1p.value z) =ᵐ[volume.restrict (upper e r : Set (E N))] (precise u ∘ Φ) := by
  obtain ⟨z,hv,hg,ha⟩ := c.pull u
  refine ⟨z,?_,ha⟩
  intro φ hφ hc hs
  obtain ⟨ψ,hψ,hcψ,hz,hi⟩ := c.lift_test hφ hc hs
  have hh := physical_test hu hψ hcψ
  rw [c.integral_pull _ (fun _ hy => term_zero _ _ _ (hz _ hy))] at hh
  refine Eq.trans (integral_congr_ae ?_) hh
  filter_upwards [hv,hg,ae_restrict_mem (upper e r).isOpen.measurableSet] with x hb hd hx
  have h := hi x hx.1
  rw [term,term,tensor_apply,hb,hd,c.grad_cancel hx.1,c.lift_grad hφ hx.1 h,h.eq_of_nhds,
    Function.comp_apply,Function.comp_apply,c.inv hx.1,euclid,innerSL_apply_apply,mass]
  ring

end Chart
end Corner.Flatten
