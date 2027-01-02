module
public import Resonant.Diameter.Packing
@[expose] public noncomputable section
namespace Corner.Diameter
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 390000
variable {n : ℕ} {x y z u : E n} {K S T : Set (E n)} {a b c t r R : ℝ}
open MeasureTheory.Measure
variable {μ : Measure (E n)} [μ.IsAddHaarMeasure]

open OuterMeasure
def budget (n : ℕ) (ε : ℝ≥0∞) : OuterMeasure (E n) :=
  mkMetric'.pre (fun S => ediam S ^ (n:ℝ)) ε

lemma under {ε : ℝ≥0∞} (he : 0 < ε) (S : Set (E n)) :
    budget n ε S ≤ μH[(n:ℝ)] S := by
  change _ ≤ (μH[(n:ℝ)] : Measure (E n)).toOuterMeasure S
  rw [hausdorffMeasure,mkMetric_toOuterMeasure]
  exact (le_iSup₂_of_le ε he (le_refl (budget n ε)) :
    budget n ε ≤ OuterMeasure.mkMetric (fun t => t ^ (n:ℝ))) S

lemma budget_le {ε : ℝ≥0∞} (he : 0 < ε) :
    budget n ε (unit n) ≤ model n (unit n) := by
  obtain ⟨δ,_,hδ,hε⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
  obtain ⟨A,hA,hc,hd,h⟩ := packing (n := n) (ENNReal.ofReal_pos.mp hδ)
  let T := ⋃ p ∈ A, disks n p
  have hv : budget n ε (unit n \ T) = 0 := le_bot_iff.mp ((under he _).trans_eq h)
  have ht : T ⊆ unit n := iUnion₂_subset fun p hp => (hA hp).2.2
  have hb : budget n ε (unit n) ≤ budget n ε T := by
    rw [← measure_sdiff_null (s := unit n) hv]
    exact measure_mono (fun _ hx => by_contra fun hn => hx.2 ⟨hx.1,hn⟩)
  refine (hb.trans ((measure_biUnion_le _ hc _).trans ?_)).trans (measure_mono ht)
  unfold T
  rw [measure_biUnion hc hd (fun _ _ => measurableSet_closedBall)]
  apply tsum_le_tsum
  rintro ⟨⟨x,r⟩,hp⟩
  have hr : 0 < r := (hA hp).1
  have hl : 2*r ≤ δ := (hA hp).2.1
  change budget n ε (closedBall x r) ≤ model n (closedBall x r)
  rw [model_ball _ hr.le]
  have hk := (balls x r).trans ((ENNReal.ofReal_le_ofReal hl).trans hε.le)
  refine (mkMetric'.pre_le (m := fun S : Set (E n) => ediam S ^ (n:ℝ)) hk).trans ?_
  rw [ENNReal.rpow_natCast]
  exact pow_le_pow_left' (balls x r) _

lemma upper_unit (n : ℕ) : μH[(n:ℝ)] (unit n) ≤ (2:ℝ≥0∞)^n := by
  rw [← unit_model]
  have h := OuterMeasure.mkMetric'.tendsto_pre
    (fun S : Set (E n) => ediam S ^ (n:ℝ)) (unit n)
  change (μH[(n:ℝ)] : Measure (E n)).toOuterMeasure (unit n) ≤ _
  rw [hausdorffMeasure,mkMetric_toOuterMeasure]
  apply le_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact budget_le he


end Corner.Diameter
