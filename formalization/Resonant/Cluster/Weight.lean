module
public import Corner.Cluster
public import Resonant.Reduce.Real
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}

/-- The spatial multiplier is fixed. The positive scalar c(h) only
changes normalization of the frame and the energy. -/
structure Weight (B : Base N) where
  field : Field N
  smooth : Smooth B.d.closed field
  pos : ∀ x ∈ B.d.closed, 0 < field x

namespace Weight
variable (β : Weight B)

def vec : X B := res B (show ContinuousOn β.field B.d.closed from
  fun _ hx => (β.smooth _ hx).continuousAt.continuousWithinAt)
def inv : X B := res B (show ContinuousOn (fun x => (β.field x)⁻¹) B.d.closed from
  fun _ hx => ((β.smooth _ hx).continuousAt.inv₀ (β.pos _ hx).ne').continuousWithinAt)
def density : X B := β.inv * β.inv
def square : X B := β.vec * β.vec

lemma vec_apply (x : B.d.closed) : β.vec x = β.field x := rfl
lemma inv_apply (x : B.d.closed) : β.inv x = (β.field x)⁻¹ := rfl
lemma den (x : B.d.closed) : β.density x = 1/(β.field x)^2 := by
  rw [density,ContinuousMap.mul_apply,inv_apply,one_div,← mul_inv,sq]

lemma sq_apply (x : B.d.closed) : β.square x = (β.field x)^2 := by
  rw [square,ContinuousMap.mul_apply,vec_apply,sq]

lemma vec_inv : β.vec * β.inv = 1 := by
  ext x
  rw [ContinuousMap.mul_apply,vec_apply,inv_apply,mul_inv_cancel₀ (β.pos _ x.2).ne']
  rfl

lemma invert : β.square * β.density = 1 := by
  rw [square,density,mul_mul_mul_comm,vec_inv,one_mul]

@[simp] lemma cancel (u : X B) : β.square * (β.density*u) = u := by
  rw [← mul_assoc,invert,one_mul]

@[simp] lemma cancel' (u : X B) : β.density * (β.square*u) = u := by
  rw [← mul_assoc,mul_comm β.density,invert,one_mul]

def applyInv : X B →L[ℝ] X B := ContinuousLinearMap.mul ℝ (X B) β.inv

def mass : X B →L[ℝ] X B →L[ℝ] ℝ := (pair B).bilinearComp β.applyInv β.applyInv

lemma mass_pair (u v : X B) : β.mass u v = pair B (β.inv*u) (β.inv*v) := rfl

lemma mass_left (u v : X B) : β.mass u v = pair B (β.density*u) v := by
  rw [mass_pair,density,mul_assoc,pair_mul β.inv (β.inv*u) v]

lemma comm (u v : X B) : β.mass u v = β.mass v u := pair_comm _ _

lemma mass_self (u : X B) : β.mass u u = ‖emb B (β.inv*u)‖^2 := pair_self _

lemma mass_pos (hu : u ≠ 0) : 0 < β.mass u u := by
  apply pair_pos (B := B) (u := β.inv*u)
  intro hz
  apply hu
  rw [← one_mul u,← β.vec_inv,mul_assoc,hz,mul_zero]

lemma mass_sq (u v : X B) : β.mass (β.square*u) v = pair B u v := by
  rw [mass_left,cancel']

lemma represented (hf : Realizes B f u) (hg : Realizes B g v) :
    β.mass u v = weighted B.d β.field 1 h f g := by
  rw [mass_left]
  exact pair_rep (f := fun x => 1 / (β.field x)^2 * f x)
    (fun x => by rw [ContinuousMap.mul_apply,den,← hf]) hg

lemma ordinary_le (u : X B) : ‖emb B u‖ ≤ ‖β.vec‖ * ‖emb B (β.inv*u)‖ := by
  simpa only [← mul_assoc,vec_inv,one_mul] using emb_mul β.vec (β.inv*u)

end Weight


end Corner.Cluster
