module
public import Resonant.Response.Error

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

lemma no_one {Y : Type} [NormedAddCommGroup Y] {f : ι → Y}
    (hf : Cost R true f) (h₁ : ∀ᶠ i in R.l, ‖f i‖ = 1) :
    ∀ᶠ _ in R.l, False := by
  filter_upwards [h₁,(flat_zero hf).norm.eventually
    (gt_mem_nhds (by simp : ‖(0:Y)‖ < 1))] with i hi hj
  exact hi.not_lt hj

namespace Rates

lemma no_singular (h : Rates R true F) (hw : Cost R true W)
    (he : ∀ᶠ i in R.l, (F i).equation true (W i)) :
    ∀ᶠ _ in R.l, False := by
  obtain ⟨Y,hk⟩ := Away.select_eventually (he.mono fun i hi =>
    show ∃ ξ, (F i).null (W i) ξ from hi.kernel rfl)
  have hx : Cost R true (fun i => (F i).x (Y i)) := by
    apply (((h.remainder hw he).mul_left (h.x (unit_bound hk))).sub
      ((h.mixed_error hw he hk).mul_left (Cost.const _ (2:ℝ)))).congr
    filter_upwards [he,hk,h.signs] with i h₁ h₂ h₃
    exact Point.positive_eq h₁ h₂ h₃
  have hy : Cost R true Y := by
    apply ((h.vector_rest hw hk).add (mult_cost hx h.vector)).congr
    filter_upwards with i
    rw [Point.main,sub_add_cancel]
  exact no_one hy (hk.mono fun _ hi => hi.1)

lemma no_center (h : Rates R false F) (hw : Cost R true W)
    (he : ∀ᶠ i in R.l, (F i).equation false (W i)) : ∀ᶠ _ in R.l, False := by
  have hb : Cost R true (fun i => (F i).scale (W i) * (F i).b) := by
    apply ((h.center rfl).mul_left (h.delta_scale W)).congr
    filter_upwards [h.signs] with i hi
    rw [← mul_assoc,mul_inv_cancel_right₀ hi.delta_pos.ne']
  have h₁ : Cost R true (fun _ => (1:ℝ)) := by
    apply ((neg_cost (h.remainder hw he)).sub (hb.mul (h.x hw).bounded)).congr
    filter_upwards [he,h.signs] with i hi hs
    exact Point.negative_eq hi hs
  exact no_one h₁ (Eventually.of_forall fun _ => norm_one)

theorem exclude (h : Rates R σ F) (hw : Cost R true W)
    (he : ∀ᶠ i in R.l, (F i).equation σ (W i)) : ∀ᶠ _ in R.l, False := by
  cases σ
  · exact h.no_center hw he
  · exact h.no_singular hw he

end Rates


lemma Rates.pullback {κ : Type} {S : Regime κ} {π : κ → ι}
    (h : Rates R σ F) (ht : Tendsto π S.l R.l) (hh : ∀ i, S.h i = R.h (π i)) :
    Rates S σ (F ∘ π) :=
  ⟨ht.eventually h.signs,pull (σ := π) h.vector ht hh,pull (σ := π) h.inverse ht hh,pull (σ := π) h.profile ht hh,
    pull (σ := π) h.direction ht hh,pull (σ := π) h.mass ht hh,pull (σ := π) h.effect ht hh,pull (σ := π) h.delta ht hh,
    pull (σ := π) h.residual ht hh,fun he => pull (σ := π) (h.center he) ht hh⟩

theorem Rates.uniform {ρ : ι → ℝ} (h : Rates R σ F) (hr : Cost R true ρ) :
    ∀ᶠ i in R.l, ¬ ∃ w, ‖w‖ ≤ ρ i ∧ (F i).equation σ w := by
  let D := fun i => {w | ‖w‖ ≤ ρ i ∧ (F i).equation σ w}
  let S := across R D
  have hs := h.pullback (S := S) (range_fst R D) (fun _ => rfl)
  have hw : Cost S true (Prod.snd : ι × X B → X B) := by
    apply Cost.of_le (pull (S := S) hr (range_fst R D) (fun _ => rfl))
    exact over_iff.mpr (Eventually.of_forall fun i _ hw => hw.1.trans (le_abs_self _))
  have he := hs.exclude hw (over_iff.mpr (Eventually.of_forall fun _ _ hw => hw.2))
  filter_upwards [over_iff.mp he] with i hi
  rintro ⟨w,hw⟩
  exact hi w hw

end Corner.Response
