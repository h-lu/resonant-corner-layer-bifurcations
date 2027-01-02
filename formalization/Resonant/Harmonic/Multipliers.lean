module
public import Resonant.Harmonic.Lowering
public import Resonant.Zoom.Mirror
public import Resonant.Outside.Rounding

@[expose] public noncomputable section
namespace Corner.Harmonic
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}
open Physical Outside
variable {i j : Fin N} {F : E N →ₗ[ℝ] E N}
open Flatten
variable {m j₀ : ℕ} {w v₀ e₀ : E N} {F₀ G₀ : Field N}

def axis (w : E N) : Field N := fun x => inner ℝ w x
def r2 (x : E N) : ℝ := ‖x‖^2

lemma product_lap (hp : ContDiffAt ℝ 2 p x) (hq : ContDiffAt ℝ 2 q x) :
    Lap (fun y => p y * q y) x = Lap p x * q x + p x * Lap q x +
      2 * fderiv ℝ q x (_root_.gradient p x) := by
  rw [Up.lap_product hp hq,← inner_gradient_left,real_inner_comm,Physical.inner_eq,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← d_eq,← d_eq]
  change 2 * UC.D i p x * UC.D i q x = _
  ring

lemma axis_reg (w : E N) : ContDiff ℝ ∞ (axis w) :=
  contDiff_const.inner ℝ contDiff_id

lemma axis_grad (w x : E N) : _root_.gradient (axis w) x = w := by
  apply (InnerProductSpace.toDual ℝ (E N)).injective
  rw [toDual_gradient]
  exact (InnerProductSpace.toDual ℝ (E N) w).fderiv

lemma axis_lap (w x : E N) : Lap (axis w) x = 0 := by
  unfold axis
  simpa using Zoom.lap_linear (x := x) (innerSL ℝ w) 0

lemma r2_reg : ContDiff ℝ ∞ (r2 (N := N)) := contDiff_id.norm_sq ℝ

lemma r2_grad (x : E N) : _root_.gradient r2 x = (2:ℝ) • x := by
  apply (InnerProductSpace.toDual ℝ (E N)).injective
  rw [toDual_gradient,map_smul]
  ext y
  unfold r2
  simp

lemma Solid.axis_lap (hp : Solid l p) (x w : E N) :
    Lap (fun y => axis w y * p y) x = 2 * D p w x := by
  rw [product_lap ((axis_reg w).contDiffAt.of_le (by simp))
    (hp.reg.contDiffAt.of_le (by simp)),Harmonic.axis_lap,hp.lap,axis_grad]
  simp [D]

lemma Solid.r2_lap (hp : Solid l p) (x : E N) :
    Lap (fun y => r2 y * p y) x = (2*N+4*l)*p x := by
  rw [product_lap (r2_reg.contDiffAt.of_le (by simp))
    (hp.reg.contDiffAt.of_le (by simp)),hp.lap,r2_grad,map_smul,smul_eq_mul,hp.euler]
  rw [show Lap r2 x = 2*N from Zoom.lap_norm2 x]
  ring

end Corner.Harmonic
