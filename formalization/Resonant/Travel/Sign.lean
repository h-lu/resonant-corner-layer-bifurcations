module
public import Resonant.Travel.Modes
public import Resonant.Locality.Agree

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

lemma Link.moved (H : Link R v S U V a δ B B' D F G r f)
    (M : LowMode R v S U a δ B D F α Y) : Bound R false (closed B') (fun i => f*Y i) := by
  apply dominated (amp_rate R N)
  filter_upwards [M.amp,H.cut,H.support,R.pos] with i hi hf hs hp x _
  rw [Pi.mul_apply]
  by_cases hx : x ∈ (B i).d.Ω
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf.abs x)).trans (hi x (subset_closure hx))
  rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx),zero_mul,abs_zero]
  unfold amplitude
  positivity

abbrev sign (B : ι → Base N) (D : ι → Set (E N)) (r : ℝ) (Y W : ι → Field N) :=
  fun i => overlapSign (tube B D r i) (Y i) (W i)

abbrev errorField (B : ι → Base N) (D : ι → Set (E N)) (r : ℝ) (f : Field N)
    (Y W : ι → Field N) :=
  fun i => f*Y i - sign B D r Y W i • W i

lemma sign_poly (R : Regime ι) (B : ι → Base N) (D : ι → Set (E N)) (r : ℝ)
    (Y W : ι → Field N) : Cost R false (sign B D r Y W) :=
  Cost.of_le (Rate.const _ zero_le_one) (Eventually.of_forall fun _ => (sign_abs ..).le)

namespace Joined
variable (H : Joined R v S U V a δ B B' D F G r f L I α β Y W)
include H

lemma overlap_flat : Cost R true (fun i => correlation (B' i) f (Y i) (W i) -
    overlap (tube B D r i) (Y i) (W i)) := by
  let T := fun i => (B' i).d.Ω \ tube B' D r i
  have ht : ∀ᶠ i in R.l, T i ⊆ (B' i).d.closed :=
    Eventually.of_forall fun _ => sdiff_subset.trans subset_closure
  have h₁ := restricted (H.link.moved H.left) ht
  have h₂ := restricted (H.right.off H.link.pos) (T' := T)
    (Eventually.of_forall fun _ _ hx => ⟨subset_closure hx.1,hx.2⟩)
  have h₃ : Bound R true T (fun i => f*Y i * W i) := h₂.mul_left h₁
  refine (integrate H.link.right.setup.data H.link.right.mem ht h₃).congr ?_
  filter_upwards [H.link.tubes,H.link.symm.cut,H.link.right.label,H.link.transfer H.left,H.event]
    with i ht hf hl hu hm
  rw [ht]
  have ho := band_open (B' i).ok hl (hf.lt.trans hf.stop)
  exact correlation_eq (B' i) hu.1.continuous.continuousOn (classical_cont hm.2.2.1)
    ho.measurableSet ((band_sub le_rfl).trans (strip_domain (B' i).ok hl (hf.lt.trans hf.stop)))
    fun x hx => hf.on x (band_sub le_rfl hx)

lemma orientation : ∀ᶠ i in R.l,
    0 < sign B D r Y W i * overlap (tube B D r i) (Y i) (W i) ∧
    sign B D r Y W i * correlation (B' i) f (Y i) (W i) = |correlation (B' i) f (Y i) (W i)| := by
  filter_upwards [H.almost 1,H.overlap_flat 1,R.zero.eventually (Iic_mem_nhds
    (by norm_num : (0:ℝ) < 1/4))] with i hi he hp
  rw [Real.rpow_one] at hi he
  exact positive_sign (hi.trans hp) (he.trans hp)

lemma distance : Cost R true (mass B' (errorField B D r f Y W)) := by
  intro K
  filter_upwards [H.orientation,H.event,H.almost (K+K+1),H.link.cut,H.link.left.label,
    H.link.symm.support,H.link.transfer H.left,R.pos,
    R.zero.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
      with i hi hm he hf hl hs hu hp hh
  have hw := classical_cont hm.2.2.1
  dsimp only [mass,errorField]
  rw [norm_norm,sample_sub (w := sign B D r Y W i • W i) _ hu.1.continuous.continuousOn (continuousOn_const.smul hw),
    sample_scale _ hw]
  apply le_of_sq_le_sq _ (Real.rpow_nonneg hp.le K)
  refine (vec_distance (mass_le hf hl hs hm.2.1) (sample_unit (B' i) hm.2.2)
    (sign_abs ..) hi.2).trans ?_
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [Real.rpow_add_one hp.ne',Real.rpow_add hp K K,mul_left_comm,sq]
  exact mul_le_of_le_one_right (by positivity) (by change R.h i ≤ 1/2 at hh; linarith)

end Joined

end Corner.Travel
