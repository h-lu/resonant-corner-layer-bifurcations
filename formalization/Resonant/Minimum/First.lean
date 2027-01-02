module
public import Resonant.Minimum.Estimates

@[expose] public noncomputable section
namespace Corner.Minimum
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}
variable {κ θ β : ℝ} {σ : ℕ → ℝ}
open Slope
variable {g₁ y₁ c₁ G₁ : ℕ → Controls → Line} {hh : Down p.H}

namespace Estimates
variable (he : Estimates hh Ξ g₁ y₁ c₁)
include he

lemma value :
    Control.Rapid p.H (fun i r => ((Ξ i r).m 0 - p.nu i * g₁ i r 0) / p.nu i) := by
  obtain ⟨σ,G,hc,hf⟩ := he.exact_formula
  have h₁ := he.eigen_zero.left he.second.start hh
  have h₂ := (nu_small hh).left he.third.start hh
  have h₃ := he.tiny.left (he.eigen.start.mul (Rate.fixed p.H (1/4:ℝ)).poly hh) hh
  refine (((h₁.add h₂).sub h₃).add hc.base).congr ?_
  filter_upwards [hf] with i hi r u hr hu
  filter_upwards [hi r u hr hu] with a ha
  have hn := (Slope.positive hh i).ne'
  simp only [ha.self_of_nhds,terms]
  field_simp
  ring

lemma slope :
    Control.Rapid p.H (fun i r => deriv (Ξ i r).m 0 / p.nu i -
      (deriv (g₁ i r) 0 + deriv (Ξ i r).b 0 * y₁ i r 0)) := by
  obtain ⟨σ,G,hc,hf⟩ := he.exact_formula
  have h₁ := he.eigen_zero.left he.second.speed hh
  have h₂ := (nu_small hh).left he.third.speed hh
  have h₃ := he.tiny.left (he.eigen.speed.mul (Rate.fixed p.H (1/2:ℝ)).poly hh) hh
  refine (((h₁.add h₂).sub h₃).add hc.first).congr ?_
  filter_upwards [hf,he.first.regular,he.second.regular,he.third.regular,he.eigen.regular,
    regular_cubic hc] with i hi hj hk hl hm hp r u hr hu
  filter_upwards [hi r u hr hu,hj r u hr hu,hk r u hr hu,hl r u hr hu,
    hm r u hr hu,hp r u hr hu] with a ha hg hy hc' hb hG
  have hn := (Slope.positive hh i).ne'
  have db := (hb.differentiableAt (by simp)).hasDerivAt
  have dg := (hg.differentiableAt (by simp)).hasDerivAt
  have dy := (hy.differentiableAt (by simp)).hasDerivAt
  have dc := (hc'.differentiableAt (by simp)).hasDerivAt
  have dG := (hG.differentiableAt (by simp)).hasDerivAt
  have hd := ((((dg.add (db.mul dy)).const_mul (p.nu i)).add
    (dc.const_mul (p.nu i^2))).sub ((db.pow 2).div_const 4)).add dG
  rw [(hd.congr_of_eventuallyEq ha).deriv]
  norm_num
  field_simp
  ring

end Estimates


end Corner.Minimum
