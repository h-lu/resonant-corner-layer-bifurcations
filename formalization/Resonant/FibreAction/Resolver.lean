module
public import Resonant.FibreAction.Motion
public import Resonant.Folds.Tests
public import Mathlib.Topology.TietzeExtension

@[expose] public noncomputable section
namespace Corner.FibreAction
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m j : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k} {β : Weight B}

lemma dense (u : X B) :
    u ∈ closure {v : X B | ∃ f, ContDiff ℝ ∞ f ∧ Reduce.Realizes B f v} := by
  obtain ⟨F,hF⟩ := u.exists_restrict_eq B.ok.compact.isClosed
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨g,hg,hg',_⟩ := Continuous.exists_contDiff_approx ⊤ F.continuous
    (ε := fun _ => ε/2) continuous_const (fun _ => half_pos hε)
  refine ⟨res B hg.continuous.continuousOn,⟨g,hg,fun _ => rfl⟩,lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  rw [dist_comm,ContinuousMap.dist_le (half_pos hε).le,← hF]
  exact fun x => (hg' x).le

namespace Motion
variable (G : Motion B)

lemma realize (hf : Reduce.Realizes B f u) : Reduce.Realizes B (f ∘ G.g) (G.pull u) :=
  fun x => hf (G.act x)

lemma resolver (u : X B) : S B (G.pull u) = G.pull (S B u) := by
  refine (isClosed_eq ((S B).continuous.comp G.pull.continuous)
    (G.pull.continuous.comp (S B).continuous)).closure_subset_iff.mpr ?_ (dense u)
  rintro v ⟨f,hf,he⟩
  obtain ⟨w,hw,hv,hp⟩ := S_classical B (fun _ _ => hf.contDiffAt.of_le (by simp)) v he
  change S B (G.pull v) = G.pull (S B v)
  rw [S_original B (G.classical hw) (G.pull v) (fun x => ?_)]
  · exact ContinuousMap.ext (G.realize hv)
  rw [Function.comp_apply,← ShellPerturb.lap_comp]
  exact hp (G.act x)

lemma weighted (hβ : G.pull β.inv = β.inv) (u v : X B) :
    β.mass (G.pull u) (G.pull v) = β.mass u v := by
  change pair B (β.inv * G.pull u) (β.inv * G.pull v) = pair B (β.inv*u) (β.inv*v)
  simpa only [G.mul,hβ] using G.stable (β.inv*u) (β.inv*v)

lemma acts (hm : G.pull (mean B) = mean B) (hu : G.pull u = u)
    (he : Acts h u v p) : Acts h u (G.pull v) (G.pull p) := by
  rw [Acts.iff_eq] at he ⊢
  have hh := congrArg G.pull he
  simp only [map_smul,← G.resolver,map_add,G.mul,V,map_sub,hu,hm,G.one] at hh ⊢
  exact hh

end Motion

end Corner.FibreAction
