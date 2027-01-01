module
public import Resonant.Response.Algebra

@[expose] public noncomputable section
namespace Corner.Response
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Folds Away Isolate RankOne
open scoped RealInnerProductSpace
variable {N : ℕ} {B : Base N} {σ : Bool} {ι : Type} {R : Regime ι} {w ξ : X B}
  {a b c : ℝ}


variable {F : ι → Point B} {W Y : ι → X B}
open Corner.Germ

lemma absorb {T : ι → Operator B} {G : ι → X B} (ht : Cost R false T)
    (hg : Cost R true G) (hy : Cost R false Y)
    (he : ∀ᶠ i in R.l, W i + T i (W i * G i) = Y i) : Cost R false W := by
  have hl := flat_zero ((norm_cost hg).mul_left (norm_cost ht))
  apply Cost.of_le ((Rate.const R (show (0:ℝ) ≤ 2 by norm_num)).prod hy
    (Eventually.of_forall fun _ => norm_nonneg _))
  filter_upwards [he,hl.eventually (Iic_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i h hi
  have hu := (T i).le_opNorm (W i * G i)
  have ht := hu.trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
  have hm : ‖T i (W i * G i)‖ ≤ ‖W i‖ * (1/2) :=
    ht.trans (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hi (norm_nonneg _))
  have hb := norm_sub_le (Y i) (T i (W i * G i))
  rw [← eq_sub_of_add_eq h] at hb
  linarith

namespace Rates
variable (h : Rates R σ F)
include h

lemma q : Cost R true (fun i => (F i).q) := mult_cost h.delta h.direction

lemma y (hw : Cost R true W) : Cost R true (fun i => (F i).y (W i)) := hw.sub h.q

lemma x {flat : Bool} (hw : Cost R flat W) : Cost R flat (fun i => (F i).x (W i)) :=
  pair_right h.vector hw

lemma main (hw : Cost R true W) : Cost R true (fun i => (F i).main (W i)) :=
  mult_cost (h.x hw) h.vector

lemma sq_scale (W : ι → X B) :
    Cost R false (fun i => (F i).scale (W i) * ((F i).x (W i))^2) :=
  Cost.of_le h.mass (h.signs.mono fun _ hi => hi.x_scale _)

lemma delta_scale (W : ι → X B) :
    Cost R false (fun i => (F i).scale (W i) * (F i).δ) :=
  Cost.of_le h.effect (h.signs.mono fun _ hi => hi.delta_scale _)

lemma scaled_q (W : ι → X B) :
    Cost R false (fun i => (F i).scale (W i) • (F i).q) :=
  (h.direction.smul (h.delta_scale W)).congr
    (Eventually.of_forall fun _ => smul_smul ..)

lemma scaled_E (W : ι → X B) :
    Cost R true (fun i => (F i).scale (W i) • (F i).E) := by
  apply (h.residual.smul (h.delta_scale W)).congr
  filter_upwards [h.signs] with i hi
  rw [smul_smul,mul_inv_cancel_right₀ hi.delta_pos.ne']

lemma scaled_square (W : ι → X B) :
    Cost R false (fun i => (F i).scale (W i) • ((F i).main (W i))^2) :=
  ((h.vector.mul h.vector).smul (h.sq_scale W)).congr
    (Eventually.of_forall fun _ => by dsimp only; rw [Point.main_square,smul_smul])

lemma scaled_shift (W : ι → X B) :
    Cost R false (fun i => (F i).scale (W i) •
      ((F i).E - (F i).P * (F i).q + ((F i).main (W i))^2)) :=
  (((h.scaled_E W).bounded.sub ((h.scaled_q W).mul_left h.profile)).add
    (h.scaled_square W)).congr (Eventually.of_forall fun _ =>
      by dsimp only; rw [smul_add,smul_sub,← mul_smul_comm])

lemma scaled_rest (hw : Cost R true W)
    (he : ∀ᶠ i in R.l, (F i).equation σ (W i)) :
    Cost R false (fun i => (F i).scale (W i) • (F i).rest (W i)) := by
  apply absorb h.inverse ((h.y hw).add (h.main hw))
    ((neg_cost (apply_right h.inverse (h.scaled_shift W))).sub (h.scaled_q W))
  filter_upwards [he] with i hi
  rw [smul_mul_assoc,map_smul,← smul_add,Point.rest_eq hi,smul_sub,smul_neg,map_smul]

end Rates

end Corner.Response
