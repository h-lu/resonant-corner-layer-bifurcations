module
public import Resonant.ShapePeel.Rows

@[expose] public noncomputable section
namespace Corner.ShapePeel
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide
open ShapePotential (read)
variable {R T : ShapeOrder.Family} {A E : ℕ → Profile}
open ShapeKinetic

def vary (u du : ℝ) (r dr : Row) (i j : Axis) :=
  u*r i*dr j + (u*dr i + du*r i)*r j

lemma vary_swap (u du : ℝ) (r dr : Row) (i j : Axis) :
    vary u du r dr i j = vary u du r dr j i := by
  unfold vary
  ring

def first (B : Block v P) (i j : Axis) : Profile := fun p z =>
  vary 1 (z * deriv (zz P p) 0) Strip.normal (normalD P p z) i j +
  vary (p.1^2) (z * deriv (xx P p) 0) Strip.tangent (tangentD P p z) i j +
  outer (potentialD B p z) val i j

lemma radial_start (hf : TorusFamily P) (hi : I ⊆ P.I) (ho : IsOpen I) (i j : Axis) :
    Start I (fun q p => outer (slide (zz P) q p) (normalRow P q p) i j -
      outer 1 Strip.normal i j) 0
      (fun p z => vary 1 (z * deriv (zz P p) 0) Strip.normal (normalD P p z) i j) := by
  have h := ((zz_start hf hi).mul (normal_start hf hi ho i) ho).mul (normal_start hf hi ho j) ho
  apply (h.sub (Start.constant I (outer 1 Strip.normal i j)) ho).congr
  · intro p hp
    exact funext fun z => sub_self _
  rw [sub_zero]
  exact fun _ _ => rfl

lemma angular_start (hf : TorusFamily P) (hi : I ⊆ P.I) (ho : IsOpen I) (i j : Axis) :
    Start I (fun q p => outer (slide (xx P) q p) (tangentRow P q p) i j -
      outer (q.1^2) Strip.tangent i j) 0
      (fun p z => vary (p.1^2) (z * deriv (xx P p) 0) Strip.tangent (tangentD P p z) i j) := by
  have h := ((xx_start hf hi).mul (tangent_start hf hi ho i) ho).mul (tangent_start hf hi ho j) ho
  have hu : Symbolic I (rho^2) :=
    ⟨_,Growing.fixed ((ShapeKinetic.square (rho_reg I)).cut 0)⟩
  have hc (i : Axis) : Symbolic I (fun _ _ => Strip.tangent i) := ⟨_,Growing.constant _ _⟩
  apply (h.sub (Start.fixed ((hu.mul (hc i) ho).mul (hc j) ho)) ho).congr
  · intro p hp
    exact funext fun z => sub_self _
  rw [sub_zero]
  exact fun _ _ => rfl

lemma scalar_start (B : Block v P) (i j : Axis) :
    Start (interior B.K) (fun q p => outer (ShapeKinetic.potential B q p) val i j)
      0 (fun p z => outer (potentialD B p z) val i j) := by
  have h := ((potential_start B).mul (Start.constant _ (val i)) isOpen_interior).mul
    (Start.constant _ (val j)) isOpen_interior
  simp only [zero_mul,zero_add] at h
  exact h

lemma change_start (B : Block v P) (i j : Axis) :
    Start (interior B.K) (change B i j) 0 (first B i j) := by
  have hi := interior_subset.trans B.inside
  have h := ((radial_start B.family hi isOpen_interior i j).add
    (angular_start B.family hi isOpen_interior i j) isOpen_interior).add
    (scalar_start B i j) isOpen_interior
  rw [zero_add,zero_add] at h
  exact h

lemma first_swap (B : Block v P) (i j : Axis) : first B i j = first B j i := by
  ext p z
  rw [first,first,vary_swap _ _ _ _ i j,vary_swap (p.1^2) _ _ _ i j]
  unfold outer
  ring

end Corner.ShapePeel
