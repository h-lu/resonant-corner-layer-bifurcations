module
public import Resonant.Travel.Commutator

@[expose] public noncomputable section
namespace Corner.Travel
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
open Physical Outside Nonlinear Folds Reduce Away Locality RankOne Mobile
variable {N : ℕ} {d e : Data N} {x y z : E N} {u w f g φ ψ : Field N}
  {U V : Refs N} {S : Set (Data N)} {v : Normal} {δ : Line}
  {i j k n : ℕ} {a b c h r s t L K C ε : ℝ}
  {ι : Type} {R : Regime ι} {B B' : ι → Base N} {D T T' : ι → Set (E N)}
  {F G : ι → Family N} {Y W : ι → Field N} {α β : ι → ℝ} {I : ι → ℕ}

lemma change_defect (d e : Data N) (F G : Family N) (hh : 0 < h) (a : ℝ) (u : Field N) (x) :
    defect e G h a (f*u) x = defect d F h a (f*u) x -
      (Z d F h x - Z e G h x)*u x*f x := by
  rw [defect_eq _ _ hh,defect_eq _ _ hh,Pi.mul_apply]; ring

namespace Link
variable (H : Link R v S U V a δ B B' D F G r f) (M : LowMode R v S U a δ B D F α Y)
include H M

lemma transfer : ∀ᶠ i in R.l, ContDiff ℝ ∞ (f*Y i) ∧ ClassicalField (B' i).d (f*Y i) := by
  filter_upwards [H.support,H.symm.support,M.interior] with i hs hs' hi
  exact transfer_classical (B' i) H.smooth hs hs' hi

lemma own : Bound R true (closed B)
    (fun i => defect (B i).d (F i) (R.h i) (α i) (f*Y i)) := by
  refine (((Cost.zero (Y := ℝ) (across R (closed B)) true).sub
    ((H.commutator M).mul_left (Cost.pow _ 2)))).congr (over_iff.mpr ?_)
  filter_upwards [M.event,H.left.regular,R.pos] with i hm hr hp x hx
  rw [zero_sub]
  exact comm_eq hp hr.1 (B i).ok H.smooth hm.2 hx

lemma residual : Bound R true (closed B')
    (fun i => defect (B' i).d (G i) (R.h i) (α i) (f*Y i)) := by
  let T := fun i => (B i).d.Ω ∩ (B' i).d.closed
  have ht : ∀ᶠ i in R.l, T i ⊆ (B i).d.closed :=
    Eventually.of_forall fun _ => inter_subset_left.trans subset_closure
  have ht' : ∀ᶠ i in R.l, T i ⊆ (B' i).d.closed := Eventually.of_forall fun _ => inter_subset_right
  have h₁ := H.match_potential M ht ht'
  have h₂ := fixed H.left.setup.data H.left.mem ht H.smooth.continuous
  have he := (restricted (H.own M) ht).sub (h₁.mul h₂)
  refine rapidly.mpr fun K => ?_
  filter_upwards [over_iff.mp (he K),H.support,R.pos] with i hi hs hp x hx
  by_cases hx' : x ∈ (B i).d.Ω
  · rw [change_defect (B i).d _ (F i) _ hp]
    exact hi _ ⟨hx',hx⟩
  rw [defect_zero hs hx' hp,abs_zero]
  positivity

lemma loss : Bound R true (closed B) (fun i => (1-f)*Y i) := by
  refine rapidly.mpr fun K => ?_
  filter_upwards [rapidly.mp (M.off H.pos) K,H.cut,R.pos] with i hi hf hp x hx
  rw [Pi.mul_apply,abs_mul]
  by_cases hx' : x ∈ tube B D r i
  · rw [Pi.sub_apply,Pi.one_apply,hf.on x (band_sub le_rfl hx'),sub_self,abs_zero,zero_mul]
    positivity
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf.excess _)).trans (hi x ⟨hx,hx'⟩)

lemma cut_cost : Bound R false (closed B) (fun i => f*Y i) :=
  M.cost.mul_left (fixed H.left.setup.data H.left.mem (Eventually.of_forall fun _ => Subset.rfl)
    H.smooth.continuous)

end Link

end Corner.Travel
