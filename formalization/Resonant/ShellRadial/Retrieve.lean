module
public import Resonant.ShellRadial.Normalize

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

lemma retrieve (hN : 2 ≤ N) (hh : 0 < h) (hV : radialPotential F h V₀)
    (hc : ContinuousOn V₀ band) (hp : Solid l p) (hu : Angular.br p p = 1)
    (hψ : Mode (shell N) h F μ (angularLift f p)) :
    UnitState N h (h^2 * eigen N l) V₀ μ (coeff p (angularLift f p)) := by
  have ha := project hN hh hV hc hψ hp
  refine ⟨ha,?_⟩
  let g := coeff p (angularLift f p)
  have he : Same (shell N) (angularLift g p) (angularLift f p) := by
    intro x hx
    have h : g ‖x‖ = f ‖x‖ := by
      unfold g
      rw [coeff_lift (closed_bounds hx),hu,mul_one]
    simp only [angularLift,h]
  have ht : Pairing (shell N) (angularLift g p) (angularLift g p) = 1 := by
    apply Eq.trans _ hψ.2.1
    refine setIntegral_congr_fun shell_open.measurableSet fun x hx => ?_
    rw [he (subset_closure hx)]
  rw [lift_pair hN ha.cont ha.cont hp.reg.continuous.continuousOn hp.reg.continuous.continuousOn,
    hu,mul_one] at ht
  exact ht

lemma from_mode (hN : 3 ≤ N) (hh : 0 < h) (hV : radialPotential F h V₀)
    (hc : ContinuousOn V₀ band) (hψ : Mode (shell N) h F μ ψ) :
    ∃ (l : ℕ) (i : Fin (Homogeneous.dim N l)) (a : ℝ), 0 < a ∧
      UnitState N h (h^2 * eigen N l) V₀ μ (a • coeff ((Homogeneous.frame hN l).vec i) ψ) := by
  by_contra! he
  have hz : Same (shell N) ψ 0 := by
    apply coeff_zero hN (Homogeneous.frame hN) (Nonlinear.classical_cont hψ.1)
    intro l i r hr
    by_contra hn
    have hu := project (by omega) hh hV hc hψ ((Homogeneous.frame hN l).solid i)
    obtain ⟨a,ha,h⟩ := hu.normalize ⟨r,hr,hn⟩
    exact he l i a ha h
  have h : Pairing (shell N) ψ ψ = ∫ _ in (shell N).Ω, (0:ℝ) := by
    refine setIntegral_congr_fun shell_open.measurableSet fun x hx => ?_
    simp only [hz (subset_closure hx),Pi.zero_apply,mul_zero]
  rw [hψ.2.1,integral_zero] at h
  exact one_ne_zero h


end Corner.ShellRadial
