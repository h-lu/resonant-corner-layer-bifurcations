module
public import Resonant.Locality.Sign

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


lemma vec_distance {z w : X B} (hz : ‖emb B z‖^2 ≤ 1) (hw : pair B w w = 1)
    (hs : |s| = 1) (he : s * pair B w z = |pair B w z|) :
    ‖emb B (z - s • w)‖ ^ 2 ≤ 2 * (1 - |pair B w z|) := by
  rw [← pair_self]
  simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,hw,mul_one]
  rw [pair_self,Folds.pair_comm z w]
  have hh : s^2 = 1 := by rw [← sq_abs,hs,one_pow]
  linarith only [hz,he,hh]

def delta (B : Base N) (T : Set (E N)) (f : Field N) (Y W : ι → Field N) := fun i =>
  sample B (f*Y i) - choice T Y W i • sample B (W i)

variable {L : ℝ} {I : ι → ℕ}
namespace Aligned
variable (H : Aligned R v B B' D U V F G S a L I α β Y W)
include H

lemma distance (hf : SliceCut B.d D b c f) (hf' : SliceCut B'.d D b c f) :
    Cost R true (fun i => emb B' (delta B' (band B'.d D b) f Y W i)) := by
  intro K
  filter_upwards [H.orientation hf hf',H.event,H.almost hf hf' (K+K+1),
    R.pos,R.zero.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with i hi hm he hp hh
  apply le_of_sq_le_sq _ (Real.rpow_nonneg hp.le K)
  refine (vec_distance (mass_le hf H.bridge.left.label (hf'.support H.bridge.right.label) hm.2.1)
    (sample_unit B' hm.2.2) (sign_abs ..) hi.2).trans ?_
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Real.rpow_add_one hp.ne',Real.rpow_add hp K K,mul_left_comm,sq]
  exact mul_le_of_le_one_right (by positivity) (by change R.h i ≤ 1/2 at hh; linarith)

end Aligned

end Corner.Locality
