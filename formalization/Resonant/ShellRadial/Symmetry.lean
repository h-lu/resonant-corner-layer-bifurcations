module
public import Resonant.ShellRadial.Green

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

lemma test_action (hN : 2 ≤ N) (hh : 0 < h) (hV : radialPotential F h V₀)
    (hc : ContinuousOn V₀ band) (hf : Profile f) (hp : Solid l p)
    (hψ : ContinuousOn ψ (shell N).closed) :
    Pairing (shell N) (P (shell N) h F (angularLift f p)) ψ =
      radialInt N (op N h (h^2 * eigen N l) V₀ f * coeff p ψ) := by
  rw [← test_pair hN (op_cont hc hf _ _ _) hp.reg.continuous.continuousOn hψ]
  exact setIntegral_congr_fun shell_open.measurableSet
    (fun x hx => congrArg (· * ψ x) (action hh hV hf hp (subset_closure hx)))

lemma pair_action (hN : 2 ≤ N) (hh : 0 < h) (hV : radialPotential F h V₀)
    (hc : ContinuousOn V₀ band) (hf : Profile f) (hp : Solid l p) (hg : Profile g) :
    Pairing (shell N) (P (shell N) h F (angularLift f p)) (angularLift g p) =
      radialInt N (op N h (h^2 * eigen N l) V₀ f * g) * Angular.br p p := by
  rw [← lift_pair hN (op_cont hc hf _ _ _) hg.cont
    hp.reg.continuous.continuousOn hp.reg.continuous.continuousOn]
  exact setIntegral_congr_fun shell_open.measurableSet
    (fun x hx => congrArg (· * angularLift g p x) (action hh hV hf hp (subset_closure hx)))

lemma radial_symmetric (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band)
    (hf : Profile f) (hg : Profile g) (L : ℝ) :
    radialInt N (op N h L V₀ f * g) = radialInt N (op N h L V₀ g * f) := by
  let W := fun r => L/r^2 + V₀ r
  let F : Field N := fun x => h * W ‖x‖ / 2
  have hw : ContinuousOn W band :=
    (continuousOn_const.div (continuousOn_id.pow 2) (fun _ hr =>
      pow_ne_zero _ (band_pos hr).ne')).add hc
  have hF : radialPotential F h W := by
    intro x _
    unfold F
    field_simp
  have hp := Solid.cst (N := N) 1
  have he := self_adjoint (geometry hN) hh (radial_cont hh hF hw)
    (hf.classical hp hN) (hg.classical hp hN)
  rw [pair_action hN hh hF hw hf hp hg,pair_action hN hh hF hw hg hp hf] at he
  have h₁ (u : Line) : op N h (h^2 * eigen N 0) W u = op N h L V₀ u := by
    funext r
    simp [op,eigen,W]
  have h₂ : Angular.br (fun _ : E N => 1) (fun _ => 1) = mass N := by
    simp [Angular.br,Pi.mul_def,mass]
  rw [h₁,h₁,h₂] at he
  exact mul_right_cancel₀ (mass_pos hN).ne' he


end Corner.ShellRadial
