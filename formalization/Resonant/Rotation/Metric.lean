module
public import Resonant.Rotation.Ray

@[expose] public noncomputable section
namespace Corner.Rotation
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}

lemma ray_dist (he : ‖e‖ = 1) (a b : E (k+1)) :
    dist (ray e a) (ray e b) = dist a b := by
  rw [dist_eq_norm,← map_sub,ray_norm he,dist_eq_norm]

lemma norm (x : E (k+1+j)) : ‖quotient (k+1) j x‖ = ‖x‖ := by
  have h : ‖quotient (k+1) j x‖^2 = ‖x‖^2 := by rw [polar,front,height,(big k j).norm_sq x]
  nlinarith [norm_nonneg (quotient (k+1) j x),norm_nonneg x]

lemma contract (x y : E (k+1+j)) :
    dist (quotient (k+1) j x) (quotient (k+1) j y) ≤ dist x y := by
  have hq : ⟪x,y⟫ ≤ ⟪quotient (k+1) j x,quotient (k+1) j y⟫ := by
    rw [(big k j).pairing x y,split_inner (quotient (k+1) j x),front,front,height,height]
    exact add_le_add le_rfl (real_inner_le_norm ..)
  have hs : dist (quotient (k+1) j x) (quotient (k+1) j y)^2 ≤ dist x y^2 := by
    rw [dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,norm,norm]
    linarith
  exact le_of_sq_le_sq hs dist_nonneg

lemma continuous (k j : ℕ) : Continuous (quotient (k+1) j) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa using contract x y).continuous

def dir (x : E (k+1+j)) := ‖(big k j).snd x‖⁻¹ • (big k j).snd x

lemma dir_norm (hx : 0 < tau (quotient (k+1) j x)) : ‖dir (k := k) (j := j) x‖ = 1 := by
  rw [height] at hx
  rw [dir,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),inv_mul_cancel₀ hx.ne']

lemma recover (hx : 0 < tau (quotient (k+1) j x)) :
    ray (dir (k := k) (j := j) x) (quotient (k+1) j x) = x := by
  rw [height] at hx
  apply (big k j).ext
  · rw [ray_fst,front]
  rw [ray_snd,height,dir,smul_inv_smul₀ hx.ne']

lemma fixed (he : ‖e‖ = 1) (ha : 0 < tau a) :
    dir (k := k) (j := j) (ray e a) = e := by
  rw [dir,ray_snd,norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_pos ha,inv_smul_smul₀ ha.ne']

lemma direction (hx : 0 < tau (quotient (k+1) j x)) :
    ‖(big k j).snd x‖ • dir (k := k) (j := j) x = (big k j).snd x := by
  rw [height] at hx
  exact smul_inv_smul₀ hx.ne' _

lemma gap (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (a b : E (k+1)) :
    dist (ray e a) (ray w b)^2 = dist a b^2 + tau a * tau b * ‖e-w‖^2 := by
  rw [dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,norm_sub_sq_real,
    ray_norm he,ray_norm hw,(big k j).pairing (ray e a) (ray w b),ray_fst,ray_fst,
    ray_snd,ray_snd,real_inner_smul_left,real_inner_smul_right,split_inner a b,he,hw]
  ring

lemma unique (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (ha : 0 < tau a) (hb : 0 < tau b)
    (hd : dist (ray e a) (ray w b) = dist a b) : w = e := by
  have h := gap he hw a b
  rw [hd,eq_comm,add_eq_left] at h
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp h).resolve_left (mul_pos ha hb).ne')))).symm

end Corner.Rotation
