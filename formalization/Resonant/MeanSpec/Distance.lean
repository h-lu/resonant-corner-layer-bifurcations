module
public import Resonant.MeanSpec.Overlap

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}
variable (H : Aligned R v B S D Λ a δ P Q F G L I α β Y W)
include H

def diff (B : Base N) (T : Set (E N)) (Y W : ι → Field N) := fun i =>
  sample B (Y i) - choice T Y W i • sample B (W i)

lemma Aligned.distance (hb : 0 < b) (hb' : b < B.d.r₀) :
    Cost R true (fun i => emb B (diff B (band B.d D b) Y W i)) := by
  intro K
  filter_upwards [H.orientation hb hb',H.event,H.almost (K+K+1),
    R.pos,R.zero.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with i hi hm he hp hh
  apply le_of_sq_le_sq _ (Real.rpow_nonneg hp.le K)
  have h₀ : ‖emb B (sample B (Y i))‖^2 ≤ 1 := by rw [← pair_self,sample_unit B hm.2.1]
  refine (vec_distance h₀ (sample_unit B hm.2.2) (sign_abs ..) hi.2).trans ?_
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Real.rpow_add_one hp.ne',Real.rpow_add hp K K,mul_left_comm,sq]
  exact mul_le_of_le_one_right (by positivity) (by change R.h i ≤ 1/2 at hh; linarith)

lemma Aligned.sup (hb : 0 < b) (hb' : b < B.d.r₀) :
    Cost R true (diff B (band B.d D b) Y W) := by
  have hr := H.bridge.residual H.left
  have he := hr.add (Isolate.mult_cost H.close
    (H.right.cost.smul (sign_cost R (band B.d D b) Y W)))
  apply action_gain (H.bridge.right.jets 0).value H.left.value he (H.distance hb hb')
  filter_upwards [H.bridge.quasi H.left 1,H.right.acts,R.pos] with i hi hh hp
  obtain ⟨A⟩ := resolution B hp hi.regular
  have hv := hi.action A
  rw [base_sample A] at hv
  exact action_sub hv hh _


end Corner.MeanSpec
