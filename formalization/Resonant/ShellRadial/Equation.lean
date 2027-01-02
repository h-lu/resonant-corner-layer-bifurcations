module
public import Resonant.ShellRadial.Tests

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

structure Channel (N : ℕ) (h L : ℝ) (V : Line) (μ : ℝ) (f : Line) : Prop extends Profile f where
  eqn : ∀ r ∈ interiorR, op N h L V f r = μ * f r

structure UnitState (N : ℕ) (h L : ℝ) (V : Line) (μ : ℝ) (f : Line) : Prop
    extends Channel N h L V μ f where
  unit : radialInt N (f*f) = 1

lemma mode_pair (hd : Geometry d) (hh : 0 < h) (hF : ContinuousOn F d.closed)
    (hp : ClassicalField d p) (hψ : Mode d h F μ ψ) :
    Pairing d (P d h F p) ψ = μ * Pairing d p ψ := by
  rw [self_adjoint hd hh hF hp hψ.1,Pairing,Pairing,← integral_const_mul]
  apply setIntegral_congr_fun hd.isOpen.measurableSet
  intro x hx
  dsimp only
  rw [hψ.2.2 x hx]
  ring

lemma weak_channel (hN : 2 ≤ N) (hh : 0 < h) (hV : radialPotential F h V₀)
    (hc : ContinuousOn V₀ band) (hψ : Mode (shell N) h F μ ψ)
    (hp : Solid l p) (hg : Profile g) :
    radialInt N (op N h (h^2 * eigen N l) V₀ (coeff p ψ) * g) =
      μ * radialInt N (coeff p ψ * g) := by
  have h := mode_pair (geometry hN) hh (radial_cont hh hV hc) (hg.classical hp hN) hψ
  rw [test_action hN hh hV hc hg hp (Nonlinear.classical_cont hψ.1),
    test_pair hN hg.cont hp.reg.continuous.continuousOn (Nonlinear.classical_cont hψ.1),
    mul_comm g] at h
  rw [radial_symmetric hN hh hc (coeff_reg hN hp hψ.1) hg,h]

theorem project (hN : 2 ≤ N) (hh : 0 < h) (hV : radialPotential F h V₀)
    (hc : ContinuousOn V₀ band) (hψ : Mode (shell N) h F μ ψ) (hp : Solid l p) :
    Channel N h (h^2 * eigen N l) V₀ μ (coeff p ψ) := by
  have hf := coeff_reg hN hp hψ.1
  have hv := op_cont hc hf N h (h^2 * eigen N l)
  have hu : ContinuousOn (μ • coeff p ψ) band := continuousOn_const.smul hf.cont
  refine ⟨hf,fun r hr => sub_eq_zero.mp (test_zero N (hv.sub hu) ?_ r hr)⟩
  intro g hg
  rw [sub_mul,rad_sub N (hv.mul hg.cont) (hu.mul hg.cont),smul_mul_assoc,rad_smul,
    weak_channel hN hh hV hc hψ hp hg,sub_self]

lemma Channel.lift (ha : Channel N h (h^2 * eigen N l) V₀ μ f)
    (hh : 0 < h) (hV : radialPotential F h V₀) (hp : Solid l p) (hx : x ∈ (shell N).Ω) :
    P (shell N) h F (angularLift f p) x = μ * angularLift f p x := by
  rw [action hh hV ha.toProfile hp (subset_closure hx)]
  simp only [angularLift,ha.eqn _ (show ‖x‖ ∈ interiorR from hx),mul_assoc]

lemma UnitState.mode (ha : UnitState N h (h^2 * eigen N l) V₀ μ f)
    (hN : 2 ≤ N) (hh : 0 < h) (hV : radialPotential F h V₀) (hp : Solid l p)
    (hu : Angular.br p p = 1) : Mode (shell N) h F μ (angularLift f p) := by
  refine ⟨ha.classical hp hN,?_,fun _ hx => ha.lift hh hV hp hx⟩
  rw [lift_pair hN ha.cont ha.cont hp.reg.continuous.continuousOn
    hp.reg.continuous.continuousOn,ha.unit,hu,one_mul]


end Corner.ShellRadial
