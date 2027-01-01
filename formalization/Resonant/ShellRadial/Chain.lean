module
public import Resonant.Homogeneous.Frame

@[expose] public noncomputable section
namespace Corner.ShellRadial
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}

lemma chain_d (hf : DifferentiableAt ℝ f (p x)) (hp : DifferentiableAt ℝ p x) (y : E N) :
    fderiv ℝ (f ∘ p) x y = deriv f (p x) * fderiv ℝ p x y := by
  rw [(hf.hasDerivAt.comp_hasFDerivAt x hp.hasFDerivAt).fderiv]
  simp

lemma chain_grad (hf : DifferentiableAt ℝ f (p x)) (hp : DifferentiableAt ℝ p x) :
    _root_.gradient (f ∘ p) x = deriv f (p x) • _root_.gradient p x := by
  apply (InnerProductSpace.toDual ℝ (E N)).injective
  rw [toDual_gradient,map_smul,toDual_gradient]
  ext y
  exact chain_d hf hp y

lemma chain_lap (hf : ContDiffAt ℝ 2 f (p x)) (hp : ContDiffAt ℝ 2 p x) :
    Lap (f ∘ p) x = deriv f (p x) * Lap p x +
      deriv (deriv f) (p x) * ‖_root_.gradient p x‖^2 := by
  have hd := hp.differentiableAt (by decide)
  have hu := (hf.derivWithin (by decide : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt (by decide)
  rw [UC.lap (hf.comp x hp),UC.lap hp,← real_inner_self_eq_norm_sq,inner_eq,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : UC.D i (f ∘ p) =ᶠ[𝓝 x] fun y => (deriv f ∘ p) y * UC.D i p y := by
    filter_upwards [hp.eventually (by decide),hp.continuousAt.eventually (hf.eventually (by decide))]
      with y hy hy'
    exact chain_d (hy'.differentiableAt (by decide)) (hy.differentiableAt (by decide)) _
  have he' : UC.D i (UC.D i (f ∘ p)) x =
      UC.D i (fun y => (deriv f ∘ p) y * UC.D i p y) x :=
    congrArg (fun L : E N →L[ℝ] ℝ => L (UC.basis i)) (he.fderiv_eq (𝕜 := ℝ))
  rw [he',UC.d_mul i (hu.comp x hd) ((d_smooth i hp).differentiableAt (by decide)),
    ← d_eq,show UC.D i (deriv f ∘ p) x = deriv (deriv f) (p x) * UC.D i p x from
      chain_d hu hd _,Function.comp_apply]
  ring


end Corner.ShellRadial
