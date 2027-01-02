module
public import Resonant.Scalar.Cubic

@[expose] public noncomputable section
namespace Corner.ScalarModel
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
open Germ Quadratic
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]


lemma cubic_jets {g h : ℝ → ℝ} (hg : ContDiffAt ℝ ω g 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), h t = t^2 + t^3 * g t) :
    h 0 = 0 ∧ deriv h 0 = 0 ∧ deriv (deriv h) 0 = 2 := by
  have h₁ : ∀ᶠ t in 𝓝 (0:ℝ), deriv h t = 2*t + (3*t^2*g t + t^3*deriv g t) := by
    filter_upwards [he.eventually_nhds,hg.eventually (by simp)] with t ht hs
    have hd := hasDerivAt_id' t
    simpa using ((hd.pow 2).add ((hd.pow 3).mul
      (hs.differentiableAt (by simp)).hasDerivAt)).congr_of_eventuallyEq ht |>.deriv
  refine ⟨by simp [he.self_of_nhds],by simp [h₁.self_of_nhds],?_⟩
  have hd := hasDerivAt_id' (0:ℝ)
  have hg₁ : ContDiffAt ℝ ω (deriv g) 0 := hg.analyticAt.deriv.contDiffAt
  have hh := ((hd.const_mul 2).add ((((hd.pow 2).const_mul 3).mul
    (hg.differentiableAt (by simp)).hasDerivAt).add ((hd.pow 3).mul
      (hg₁.differentiableAt (by simp)).hasDerivAt))).congr_of_eventuallyEq h₁
  simpa using hh.deriv

lemma pure_jets : ∀ᶠ u in 𝓝 (0:Core A),
    f (pure u,0) = 0 ∧ dx f (pure u,0) = 0 ∧ dx (dx f) (pure u,0) = 2 := by
  have ht : Tendsto (fun u : Core A => (u,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually pure_slice.eventually_nhds,
    ht.eventually (cubic_reg.eventually (by simp))] with u he hg
  exact cubic_jets (h := fun t => f (pure u,t)) (x_smooth hg)
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he)

lemma pure_zero : ∀ᶠ u in 𝓝 (0:Core A), (form A).c (pure u) = 0 ∧ (form A).value (pure u) = 0 := by
  have h : Tendsto (pure (A := A)) (𝓝 0) (𝓝 0) := pure_reg.continuous.tendsto 0
  have ht : Tendsto (fun u : Core A => (pure u,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    h.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (form A).crit.unique,pure_jets] with u he hj
  have hc : (form A).c (pure u) = 0 := he hj.2.1
  exact ⟨hc,by rw [Morse.value,minimum,hc,hj.1]⟩

end Corner.ScalarModel
