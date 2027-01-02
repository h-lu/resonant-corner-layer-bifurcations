module
public import Resonant.Travel.Trial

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

namespace Trial
variable (H : Trial R v S U a δ B D F)
include H

lemma reference_bound : Bound R false (closed B) (potential R B (reference U B D)) ∧
    Bound R false (closed B) (drift R U B D) := by
  obtain ⟨C,hC,h⟩ := H.setup.refs.some.bound
  constructor <;> apply scaled hC
  · filter_upwards [H.mem,H.label,R.down.eventually h] with i hm hl hi x hx
    exact (hi _ hm _ hl x hx).1
  filter_upwards [H.mem,H.label,R.down.eventually h] with i hm hl hi x hx
  exact (hi _ hm _ hl x hx).2

lemma cost : Bound R false (closed B) (potential R B F) := by
  refine (H.close.bounded.add H.reference_bound.1).congr ?_
  exact Eventually.of_forall fun _ => (sub_add_cancel ..).symm

lemma number : ∀ᶠ i in R.l, ∀ A : Resolution (B i) (R.h i) (F i (R.h i)),
    ∀ j, A.val j ≤ 1 → 2*((j:ℝ)+1)*R.h i^(N+1) < 1 := by
  filter_upwards [H.mem,H.label,H.chosen,R.down.eventually (H.setup.refs.some.number H.flat)]
    with i hm hl hc hi
  exact hi (B i) hm _ hl _ hc

end Trial

structure LowMode (R : Regime ι) (v : Normal) (S : Set (Data N)) (U : Refs N)
    (a : ℝ) (δ : Line) (B : ι → Base N) (D : ι → Set (E N)) (F : ι → Family N)
    (α : ι → ℝ) (Y : ι → Field N) : Prop where
  trial : Trial R v S U a δ B D F
  event : ∀ᶠ i in R.l, α i ≤ a ∧ Mode (B i).d (R.h i) (F i (R.h i)) (α i) (Y i)

def amplitude (N : ℕ) (h : ℝ) := 2 / (h^(3*N)*Real.sqrt (omega N))

lemma amp_rate (R : Regime ι) (N : ℕ) :
    Rate R false (fun i => amplitude N (R.h i)) := by
  have hp := omega_pos N
  have hc := (Cost.const R (2/Real.sqrt (omega N))).mul (Cost.power R (-(↑(3*N):ℝ)))
  refine Rate.mono hc (R.pos.mono fun i hi => by unfold amplitude; positivity) ?_
  filter_upwards [R.pos] with i hi
  rw [amplitude,Real.norm_of_nonneg (by positivity),Real.rpow_neg hi.le,Real.rpow_natCast]
  exact le_of_eq (by ring)

namespace LowMode
variable (M : LowMode R v S U a δ B D F α Y)
include M

lemma reg : ∀ᶠ i in R.l, ∃ g, Smooth (B i).d.closed g ∧ Same (B i).d (Y i) g := by
  filter_upwards [M.trial.regular,R.pos,M.event] with i hi hp hm
  exact mode_rep (B i) hp hi.1 hi.2 hm.2

lemma interior : ∀ᶠ i in R.l, Smooth (B i).d.Ω (Y i) := by
  filter_upwards [M.reg] with i hi
  exact same_smooth (B i).ok hi.choose_spec.1 hi.choose_spec.2

lemma value : Cost R false α := by
  obtain ⟨C,hC,h⟩ := M.trial.setup.refs.some.scaled M.trial.flat
  refine Cost.of_le (Rate.const R hC.le) ?_
  filter_upwards [M.trial.mem,M.trial.label,M.trial.chosen,M.event,R.down.eventually h]
    with i hm hl hc he hi
  exact (hi _ hm _ hl _ hc).2 _ (he.1.trans M.trial.setup.small) ⟨_,he.2⟩

lemma amp : ∀ᶠ i in R.l, SupLE (B i).d (Y i) (amplitude N (R.h i)) := by
  filter_upwards [M.trial.mem,M.trial.label,M.trial.chosen,M.event,
    R.down.eventually (M.trial.setup.refs.some.absolute M.trial.flat)] with i hm hl hc he hi
  exact hi _ hm _ hl _ hc _ (he.1.trans M.trial.setup.small) _ he.2

lemma cost : Bound R false (closed B) Y := dominated (amp_rate R N) M.amp

end LowMode

namespace LowMode
variable (M : LowMode R v S U a δ B D F α Y)
include M

lemma tail : Bound R true (fun i => (B i).d.closed \ coreTube (B i).d (D i) (R.h i)) Y := by
  refine rapidly.mpr fun K => ?_
  obtain ⟨n,hn⟩ := times_power (amp_rate R N) K
  obtain ⟨c,hc,h⟩ := M.trial.confined
  have h₀ := Mobile.exterior M.trial.setup.data M.trial.setup.pos hc n
  filter_upwards [hn,h,M.event,M.trial.regular,M.trial.mem,M.trial.label,
    R.down.eventually h₀,M.amp,R.pos] with i hi he hm h₁ hd hD h₂ hs hp x hx
  have hb : 0 ≤ amplitude N (R.h i) := by unfold amplitude; positivity
  exact (h₂ _ hd _ hD _ h₁.1 he _ hm.1 _ hm.2 _ hb hs x hx.1 hx.2).trans hi

lemma off (hr : 0 < r) : Bound R true (fun i => (B i).d.closed \ band (B i).d (D i) r) Y := by
  have hh : Tendsto (fun i => Real.sqrt (R.h i)) R.l (𝓝 0) := by simpa using R.zero.sqrt
  exact restricted M.tail ((hh.eventually (Iio_mem_nhds hr)).mono fun _ he _ hx =>
    ⟨hx.1,fun h => hx.2 (strip_sub he h)⟩)

end LowMode

end Corner.Travel
