module
public import Resonant.Cluster.Seeds
public import Resonant.Cluster.Change
public import Resonant.Cluster.Rotate
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
variable {ι : Type} {R : Regime ι} {H Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
lemma Initial.select {T' : Frame B k} {D' : MatrixR k} {l : Levels k}
    (hi : Initial β h (ref B U h) T D l a)
    (ha : At B U h) (hb : At B U (timeH h t))
    (hr : ratio h (timeH h t) ∈ Icc (3/4) (5/4))
    (he : Rotates β h (ref B U h) T D l (change β U h t) T' D')
    (hq : ‖change β U h t‖ ≤ a/8) (hf : ‖includeX β‖ * ‖T'‖ ≤ 1/8) (hm : ‖D'‖ ≤ a/8) :
    Selected β U (timeH h t) (ref B U (timeH h t)) (middle a) (T+T')
      (ratio h (timeH h t) • (D+D')) (a/2) := by
  obtain ⟨A⟩ := spectrum β hb.pos hb.field
  have ht := shift_time β ha hb
  have hn := he.invariant hi.center ht
  rw [← A.ref_eq hb] at ht hn ⊢
  apply hi.gap.select ht hr.1 hq _ (he.ortho hi.center) hn
    (block_small hi.gap.margin hr.2 hr.1 hi.norm hm)
  rw [sub_add_cancel_left]
  exact (congrArg (‖includeX β‖ * ·) (norm_neg T')).le.trans hf

lemma Setting.select {T' : ι → Frame B k} {D' : ι → MatrixR k}
    (E : Setting β U c) (ht : Cost R true τ)
    (hi : ∀ᶠ i in R.l, Initial β (R.h i) (base B U R i) (F i) (M i) (l i) (radius R L i))
    (he : ∀ᶠ i in R.l, Rotates β (R.h i) (base B U R i) (F i) (M i) (l i)
      (change β U (R.h i) (τ i)) (T' i) (D' i))
    (hf : Cost R true T') (hm : Cost R true D') :
    ∀ᶠ i in R.l, Selected β U (timeH (R.h i) (τ i)) (timeRef B U R i (τ i))
      (middle (radius R L i)) (F i + T' i)
      (ratio (R.h i) (timeH (R.h i) (τ i)) • (M i + D' i)) (halfRadius R L i) := by
  have ht₀ := flat_zero ht
  have hr := (ratio_limit ht₀).eventually (Icc_mem_nhds (by norm_num : (3:ℝ)/4 < 1)
    (by norm_num : (1:ℝ) < 5/4))
  have hp : Tendsto (fun i => ‖includeX β‖ * ‖T' i‖) R.l (𝓝 0) := by
    exact flat_zero ((norm_cost hf).mul_left (Cost.const R ‖includeX β‖))
  filter_upwards [hi,E.regular R,E.clock ht₀,he,hr,small (E.change_flat ht) L
    (by norm_num : (0:ℝ)<1/8),hp.eventually (Iic_mem_nhds (by norm_num : (0:ℝ)<1/8)),
    small hm L (by norm_num : (0:ℝ)<1/8)] with i hh ha hb he hr hq hf hm
  apply hh.select ha hb hr he _ hf
  · simpa only [radius,one_div,inv_mul_eq_div] using hm.le
  · simpa only [radius,one_div,inv_mul_eq_div] using hq.le


end Corner.Cluster
