module
public import Resonant.Outside.Bounded
public import Resonant.Nonlinear.Regular

/-! Return from the Sobolev variational problem to the classical
Neumann problem, preserving the full-space energy and cubic integral. -/
public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {A : Operator hd}

lemma Maximizer.weak (hz : Maximizer A.energy z) (T : Embedding hd) :
    WeakLap z (fun x => (A.V x * J hd z x - (J hd z x)^2)/A.k) := by
  intro w
  have he := hz.equation T w
  rw [A.eval,mixed] at he
  have hk := A.kp.ne'
  have h : (∫ x in d.Ω, (A.V x * J hd z x - (J hd z x)^2)/A.k * J hd w x) =
      ((∫ x in d.Ω, A.V x * J hd z x * J hd w x) -
       ∫ x in d.Ω, (J hd z x)^2 * J hd w x) / A.k := by
    rw [← integral_sub (A.int z w) (integrable_mixed T z w),← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [h]
  field_simp
  linarith

lemma objective_eq (hr : Represents z (fieldJet v)) : objective z = cube d v := by
  rw [objective,cube,cube]
  exact integral_congr_ae ((val hr).mono fun x hx => congrArg (·^3) hx)

lemma Maximizer.realize (hz : Maximizer A.energy z) (T : Embedding hd)
    (hA : ∀ x ∈ d.closed, ContDiffAt ℝ 1 A.V x) :
    ∃ v : Field N, ClassicalField d v ∧ Represents z (fieldJet v) ∧
      (∀ x ∈ d.closed, 0 ≤ v x) ∧ ∀ x ∈ d.Ω, A.k * Lap v x = A.V x * v x - (v x)^2 := by
  obtain ⟨C,_,hc⟩ := hz.bounded T
  let f := fun p : E N × ℝ => (A.V p.1 * p.2 - p.2^2)/A.k
  have hs : Source d f := fun x hx t =>
    ((((hA x hx).comp (x,t) contDiffAt_fst).mul contDiffAt_snd).sub
      (contDiffAt_snd.pow 2)).div_const _
  obtain ⟨v,hv,hr,he⟩ := Nonlinear.regular hs hc (hz.weak T)
  refine ⟨v,hv,hr,le_closed (f := fun _ => 0) hd continuousOn_const (classical_cont hv)
    (((hz.nonneg T).and (val hr)).mono fun x hx => hx.1.trans_eq hx.2),?_⟩
  intro x hx
  rw [he x hx]
  exact mul_div_cancel₀ _ A.kp.ne'

end Corner.Outside
