module
public import Resonant.FibreAction.Resolver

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

structure Symmetries (B : Base N) where
  moves : Set (Motion B)
  mean_eq : ∀ G ∈ moves, G.pull (mean B) = mean B

namespace Symmetries
variable (D : Symmetries B)

def fixed : Submodule ℝ (X B) where
  carrier := {u | ∀ G ∈ D.moves, G.pull u = u}
  add_mem' := fun {u v} hu hv G hG => by rw [map_add,hu G hG,hv G hG]
  smul_mem' := fun c u hu G hG => by rw [map_smul,hu G hG]
  zero_mem' := fun G _ => map_zero _

lemma mem : u ∈ D.fixed ↔ ∀ G ∈ D.moves, G.pull u = u := Iff.rfl

lemma closed : IsClosed (D.fixed : Set (X B)) := by
  rw [show (D.fixed : Set (X B)) = ⋂ G ∈ D.moves, {u | G.pull u = u} by
    ext u; simp [mem]]
  exact isClosed_biInter fun G _ => isClosed_eq G.pull.continuous continuous_id

instance : CompleteSpace D.fixed := D.closed.completeSpace_coe

lemma mul (hu : u ∈ D.fixed) (hv : v ∈ D.fixed) : u*v ∈ D.fixed :=
  fun G hG => by rw [G.mul,hu G hG,hv G hG]

lemma apply_S (hu : u ∈ D.fixed) : S B u ∈ D.fixed :=
  fun G hG => by rw [← G.resolver,hu G hG]

lemma applied (a : ℝ) (hu : u ∈ D.fixed) : V a u ∈ D.fixed :=
  fun G hG => by simp only [V,map_sub,map_smul,G.one,hu G hG,D.mean_eq G hG]

lemma inv (hw : β.vec ∈ D.fixed) : β.inv ∈ D.fixed := by
  intro G hG
  ext x
  exact congrArg Inv.inv (DFunLike.congr_fun (hw G hG) x)

lemma den (hw : β.vec ∈ D.fixed) : β.density ∈ D.fixed := D.mul (D.inv hw) (D.inv hw)

lemma sq (hw : β.vec ∈ D.fixed) : β.square ∈ D.fixed := D.mul hw hw

end Symmetries

end Corner.FibreAction
