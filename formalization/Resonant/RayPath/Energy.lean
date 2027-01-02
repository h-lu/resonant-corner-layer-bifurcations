module
public import Resonant.RayPath.Evolution

@[expose] public noncomputable section
namespace Corner.RayPath
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 490000
open PathCalc (Arc path primitive post)
variable {n : ℕ} {x p y q v w : E n} {r t : ℝ} {z : E n × E n}
variable {A : Symbol n}
open ContinuousLinearMap (const)
open ContinuousMap (evalCLM)
variable {u : Orbit n} {b : Args n} {a : unitInterval}

lemma affinely {f : ℝ → ℝ} {c : ℝ} (hf : Continuous f)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f c t) (a : unitInterval) :
    f a = f 0 + a.val*c := by
  rcases a.2.1.eq_or_lt with ha|ha
  · simp [← ha]
  obtain ⟨u,_,hu⟩ := exists_hasDerivAt_eq_slope f (fun _ => c) ha hf.continuousOn
    (fun t ht => hd t ⟨ht.1,ht.2.trans_le a.2.2⟩)
  rw [sub_zero,eq_div_iff ha.ne'] at hu
  linarith

namespace Symbol

lemma symplectic (A : Symbol n) (z : State n) : fderiv ℝ A.H z (A.vector z) = 0 := by
  rw [vector,variation,real_inner_comm,sub_self]

lemma Valid.energy (h : A.Valid z) (a : unitInterval) : A.H (A.trajectory z a) = ‖z.2‖^2 := by
  let γ := path (A.trajectory z)
  have hc : Continuous (A.H ∘ γ) := A.reg.continuous.comp (PathCalc.path_cont _)
  have hd (t) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt (A.H ∘ γ) (0:ℝ) t := by
    have he := (A.reg.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (h.flow ht)
    rw [map_smul,A.symplectic,smul_zero] at he
    exact he
  have he := affinely hc hd a
  simp only [Function.comp_apply,γ,mul_zero,add_zero,PathCalc.on_interval _ a.2,
    PathCalc.on_interval _ (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)] at he
  exact he.trans h.initial_level

end Symbol

end Corner.RayPath
