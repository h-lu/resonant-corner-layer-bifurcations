module
public import Resonant.Response.Size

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

namespace Rates
variable (h : Rates R σ F) (hw : Cost R true W)
    (he : ∀ᶠ i in R.l, (F i).equation σ (W i))
include h hw he

lemma scaled_quadratic :
    Cost R true (fun i => (F i).scale (W i) • (F i).quadratic (W i)) := by
  apply (((h.y hw).add (h.main hw)).mul_left (h.scaled_rest hw he)).congr
  filter_upwards with i
  rw [Point.quadratic_eq,smul_mul_assoc]

lemma remainder :
    Cost R true (fun i => (F i).scale (W i) * (pair B (F i).v (F i).E +
        pair B (F i).v ((F i).quadratic (W i)))) := by
  apply (pair_right h.vector ((h.scaled_E W).add (h.scaled_quadratic hw he))).congr
  filter_upwards with i
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_add]

variable (hk : ∀ᶠ i in R.l, (F i).null (W i) (Y i))
include hk

omit h hw he in
lemma unit_bound : Cost R false Y :=
  Cost.of_le (Rate.const R zero_le_one) (hk.mono fun _ hi => hi.1.le)

omit he in
lemma vector_rest : Cost R true (fun i => Y i - (F i).main (Y i)) :=
  (neg_cost (apply_right h.inverse (((h.y hw).mul (unit_bound hk)).smul
    (Cost.const R (2:ℝ))))).congr (hk.mono fun _ hi => hi.2.1)

lemma scaled_mixed :
    Cost R true (fun i => ((F i).scale (W i) * (F i).x (W i)) •
      (F i).mixed (W i) (Y i)) := by
  have h₁ := mult_cost (h.x hw) ((h.scaled_rest hw he).mul (unit_bound hk))
  have h₂ := (h.vector_rest hw hk).mul_left (h.vector.smul (h.sq_scale W))
  apply (h₁.add h₂).congr
  filter_upwards with i
  rw [Point.mixed_eq,smul_add,Point.main]
  simp only [smul_mul_assoc,smul_smul,sq,mul_assoc]
  rw [mul_comm ((F i).x (W i)) ((F i).scale (W i))]

lemma mixed_error :
    Cost R true (fun i => (F i).scale (W i) * (F i).x (W i) *
      pair B (F i).v ((F i).mixed (W i) (Y i))) := by
  apply (pair_right h.vector (h.scaled_mixed hw he hk)).congr
  filter_upwards with i
  rw [map_smul,smul_eq_mul]

end Rates

end Corner.Response
