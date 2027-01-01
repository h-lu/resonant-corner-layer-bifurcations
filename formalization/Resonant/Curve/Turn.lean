module
public import Resonant.Stream.Period
public import Resonant.Locality.Tube
public import Resonant.Reference.Distance

@[expose] public noncomputable section
namespace Corner.Curve
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {d : Data 2} {D : Set (E 2)} {T : Collar d}
  {x y w e : E 2} {f : Field 2} {g u : ℝ → E 2} {F : E 2 → E 2}
  {a b c r s t h ρ z : ℝ} {v : Normal}


def turn : E 2 →L[ℝ] E 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => !₂[-y 1,y 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

lemma turn_apply (y : E 2) : turn y = !₂[-y 1,y 0] := rfl

lemma orthogonal (y : E 2) : ⟪y,turn y⟫ = 0 := by
  simp [turn_apply,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]
  ring

lemma isometry (y : E 2) : ‖turn y‖ = ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  simp [turn_apply,dotProduct,Fin.sum_univ_two,add_comm]

def length (d : Data 2) (y : E 2) := (d.κ y)^(-1/3:ℝ)
def tangent (d : Data 2) (y : E 2) := length d y • turn (d.normal y)

lemma length_pos (hd : Geometry d) (hy : y ∈ d.surface) : 0 < length d y :=
  Real.rpow_pos_of_pos (hd.positive _ hy) _

lemma length_smooth (hd : Geometry d) (hy : y ∈ d.surface) :
    ContDiffAt ℝ ∞ (length d) y := by
  have hk : ContDiffAt ℝ ∞ d.κ y :=
    (smooth_grad (k := ∞) ((hd.gap_smooth _ hy.1).of_le (by simp))).norm ℝ
      (norm_pos_iff.mp (hd.positive y hy))
  exact hk.rpow_const_of_ne (hd.positive _ hy).ne'

lemma tangent_smooth (hd : Geometry d) (hy : y ∈ d.surface) :
    ContDiffAt ℝ ∞ (tangent d) y :=
  (length_smooth hd hy).smul (turn.contDiff.contDiffAt.comp y (Zoom.normal_inf hd hy))

lemma perp (d : Data 2) (y : E 2) : ⟪d.normal y,tangent d y⟫ = 0 := by
  rw [tangent,real_inner_smul_right,orthogonal,mul_zero]

lemma magnitude (hd : Geometry d) (hy : y ∈ d.surface) : ‖tangent d y‖ = length d y := by
  rw [tangent,norm_smul,isometry,normal_norm hd hy,mul_one,Real.norm_eq_abs,
    abs_of_pos (length_pos hd hy)]

lemma moving (hd : Geometry d) (hy : y ∈ d.surface) : tangent d y ≠ 0 :=
  norm_pos_iff.mp ((magnitude hd hy).symm ▸ length_pos hd hy)


end Corner.Curve
