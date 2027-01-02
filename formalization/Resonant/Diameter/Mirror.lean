module
public import Corner.Normal
@[expose] public noncomputable section
namespace Corner.Diameter
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 390000
variable {n : ℕ} {x y z u : E n} {K S T : Set (E n)} {a b c t r R : ℝ}

/-- Reflection in the plane of signed height t in the unit direction u. -/
structure Mirror (n : ℕ) where
  unit : E n
  norm : ‖unit‖ = 1
  height : ℝ
  pos : 0 ≤ height

namespace Mirror
variable (M : Mirror n)

def side (x : E n) : ℝ := ⟪M.unit,x⟫ - M.height
def flip (x : E n) := x - (2*M.side x) • M.unit
def fold (x : E n) := x - (2*max (M.side x) 0) • M.unit

lemma side_cont : Continuous M.side := (continuous_const.inner continuous_id).sub continuous_const
lemma flip_cont : Continuous M.flip := continuous_id.sub ((continuous_const.mul M.side_cont).smul
  continuous_const)
lemma fold_cont : Continuous M.fold := continuous_id.sub ((continuous_const.mul
  (M.side_cont.max continuous_const)).smul continuous_const)

lemma side_flip (x : E n) : M.side (M.flip x) = -M.side x := by
  simp only [flip,side,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,M.norm]
  ring

lemma flip_flip (x : E n) : M.flip (M.flip x) = x := by
  rw [flip,M.side_flip,flip,mul_neg,neg_smul,sub_neg_eq_add,sub_add_cancel]

lemma distance (x y : E n) :
    dist (M.flip x) y ^ 2 = dist x y ^ 2 + 4 * M.side x * M.side y := by
  rw [dist_eq_norm,dist_eq_norm,flip,sub_right_comm,norm_sub_sq_real,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs,M.norm,real_inner_smul_right,
    real_inner_comm M.unit,inner_sub_right,side,side]
  ring

lemma isometry : Isometry M.flip := by
  apply Isometry.of_dist_eq
  intro x y
  have he := M.distance x (M.flip y)
  rw [M.side_flip,dist_comm x,M.distance y x,dist_comm y x] at he
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith only [he])

lemma fold_left (hx : M.side x ≤ 0) : M.fold x = x := by
  simp [fold,max_eq_right hx]

lemma fold_right (hx : 0 ≤ M.side x) : M.fold x = M.flip x := by
  rw [fold,max_eq_left hx,flip]

lemma short (hx : 0 ≤ M.side x) (hy : M.side y ≤ 0) : dist (M.flip x) y ≤ dist x y := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg,M.distance]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) hy)

lemma fold_dist (x y : E n) : dist (M.fold x) (M.fold y) ≤ dist x y := by
  rcases le_total (M.side x) 0 with hx|hx <;> rcases le_total (M.side y) 0 with hy|hy
  · rw [M.fold_left hx,M.fold_left hy]
  · rw [M.fold_left hx,M.fold_right hy,dist_comm,dist_comm x y]
    exact M.short hy hx
  · rw [M.fold_right hx,M.fold_left hy]
    exact M.short hx hy
  rw [M.fold_right hx,M.fold_right hy,M.isometry.dist_eq]

lemma fold_norm (x : E n) : ‖M.fold x‖ ≤ ‖x‖ := by
  have hz : M.side 0 ≤ 0 := by simpa [side] using M.pos
  simpa only [M.fold_left hz,dist_zero_right] using M.fold_dist x 0

lemma volume_image (S : Set (E n)) : volume (M.flip '' S) = volume S := by
  have hi := M.isometry.euclideanHausdorffMeasure_image
    (d := Module.finrank ℝ (E n)) S
  simpa only [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] using hi

end Mirror


end Corner.Diameter
