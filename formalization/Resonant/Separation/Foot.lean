module
public import Corner.Basic

@[expose] public noncomputable section
namespace Corner.Round
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {N : ℕ} {o x y z : E N} {r t : ℝ} {Ω : Set (E N)}

def foot (o : E N) (r : ℝ) (x : E N) := o + (r / ‖x-o‖) • (x-o)

lemma foot_mem (hr : 0 < r) (hx : 0 < ‖x-o‖) : foot o r x ∈ Metric.sphere o r := by
  rw [mem_sphere,foot,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (div_pos hr hx).le,div_mul_cancel₀ _ hx.ne']

lemma foot_dist (hx : 0 < ‖x-o‖) : dist x (foot o r x) = |‖x-o‖-r| := by
  rw [dist_eq_norm,foot,← sub_sub,
    show x-o - (r / ‖x-o‖) • (x-o) = (1-r / ‖x-o‖) • (x-o) by rw [sub_smul,one_smul], norm_smul,Real.norm_eq_abs,
    ← abs_of_pos hx,← abs_mul]
  congr 1
  rw [abs_of_pos hx,sub_mul,one_mul,div_mul_cancel₀ _ hx.ne']

lemma foot_unique (hr : 0 < r) (hx : 0 < ‖x-o‖) (hz : z ∈ Metric.sphere o r)
    (hd : dist x z = |‖x-o‖-r|) : z = foot o r x := by
  have ht : ‖z-o‖ = r := (dist_eq_norm ..).symm.trans (mem_sphere.mp hz)
  have he : inner ℝ (x-o) (z-o) = r * ‖x-o‖ := by
    have h := congrArg (fun a : ℝ => a^2) hd
    rw [dist_eq_norm,← sub_sub_sub_cancel_right x z o,norm_sub_sq_real,sq_abs,ht] at h
    linarith only [h]
  suffices z-o = foot o r x-o by exact sub_left_injective (b := o) this
  have hu := mem_sphere.mp (foot_mem hr hx)
  rw [dist_eq_norm] at hu
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real,ht,hu,foot,add_sub_cancel_left,real_inner_smul_right,
    real_inner_comm,he]
  field_simp
  ring

lemma lower (hs : (Metric.sphere o r).Nonempty) (x : E N) :
    |‖x-o‖-r| ≤ infDist x (Metric.sphere o r) := by
  refine (le_infDist hs).mpr fun z hz => ?_
  rw [← dist_eq_norm,← mem_sphere.mp hz]
  exact abs_dist_sub_le x z o

lemma distance (hr : 0 < r) (hx : 0 < ‖x-o‖) :
    |‖x-o‖-r| = infDist x (Metric.sphere o r) :=
  le_antisymm (lower ⟨_,foot_mem hr hx⟩ x) ((infDist_le_dist_of_mem (foot_mem hr hx)).trans_eq (foot_dist hx))

lemma recover (hr : 0 < r) (hx : 0 < ‖x-o‖) :
    x = foot o r x + (‖x-o‖-r) • r⁻¹ • (foot o r x-o) := by
  rw [foot,add_sub_cancel_left,smul_smul,smul_smul,add_assoc,← add_smul,
    show r / ‖x-o‖ + ((‖x-o‖-r)*r⁻¹)*(r / ‖x-o‖) = 1 by field_simp; ring,
    one_smul,add_sub_cancel]

lemma coordinates (hr : 0 < r) (hz : z ∈ Metric.sphere o r) (ht : |t| < r) :
    let y := z + t • r⁻¹ • (z-o)
    ‖y-o‖-r = t ∧ foot o r y = z := by
  have hv : 0 < r+t := by linarith [(abs_lt.mp ht).1]
  have he : z + t • r⁻¹ • (z-o) - o = ((r+t)/r) • (z-o) := by
    rw [add_sub_right_comm,smul_smul,show (r+t)/r = 1+t*r⁻¹ by field_simp,
      add_smul,one_smul]
  have hn : ‖z + t • r⁻¹ • (z-o) - o‖ = r+t := by
    rw [he,norm_smul,Real.norm_of_nonneg (div_pos hv hr).le,← dist_eq_norm,
      mem_sphere.mp hz,div_mul_cancel₀ _ hr.ne']
  dsimp only [foot]
  rw [hn,he,smul_smul,show r / (r+t) * ((r+t)/r) = 1 by field_simp,one_smul,
    add_sub_cancel,add_sub_cancel_left]
  exact ⟨rfl,rfl⟩
end Corner.Round
