module
public import Resonant.Travel.Residual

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

lemma integrate (hs : SmoothCompactData S) (hm : ∀ᶠ i in R.l, (B i).d ∈ S)
    (ht : ∀ᶠ i in R.l, T i ⊆ (B i).d.closed) (h : Bound R true T Y) :
    Cost R true (fun i => ∫ x in T i, Y i x) := by
  obtain ⟨C,_,hv⟩ := volume_bound hs
  intro K
  filter_upwards [hm,ht,rapidly.mp h (K+1),R.pos,R.down.eventually (small_product C one_pos)]
    with i hm ht hi hp he
  have hT : volume (T i) < ⊤ := measure_mono ht |>.trans_lt (B i).ok.compact.measure_lt_top
  refine (norm_setIntegral_le_of_norm_le_const (f := Y i) hT (fun x hx => hi x hx)).trans ?_
  rw [Real.rpow_add_one hp.ne',mul_assoc]
  apply mul_le_of_le_one_right (Real.rpow_nonneg hp.le _)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (hv _ hm _ ht) hp.le).trans he

lemma pair_small (hs : SmoothCompactData S) (hm : ∀ᶠ i in R.l, (B i).d ∈ S)
    (hy : ∀ᶠ i in R.l, ContinuousOn (Y i) (B i).d.closed)
    (hw : ∀ᶠ i in R.l, ContinuousOn (W i) (B i).d.closed)
    (h : Bound R true (closed B) (fun i => Y i * W i)) :
    Cost R true (fun i => pair (B i) (sample (B i) (Y i)) (sample (B i) (W i))) := by
  have ht : ∀ᶠ i in R.l, domain B i ⊆ (B i).d.closed :=
    Eventually.of_forall fun _ => subset_closure
  refine (integrate hs hm ht (restricted h ht)).congr ?_
  filter_upwards [hy,hw] with i hi hj
  exact pair_rep (read_sample (B i) hi) (read_sample (B i) hj)

abbrev mass (B : ι → Base N) (Y : ι → Field N) :=
  fun i => ‖emb (B i) (sample (B i) (Y i))‖

lemma mass_small (hs : SmoothCompactData S) (hm : ∀ᶠ i in R.l, (B i).d ∈ S)
    (hy : ∀ᶠ i in R.l, ContinuousOn (Y i) (B i).d.closed)
    (h : Bound R true (closed B) Y) : Cost R true (mass B Y) := by
  have h₁ := pair_small hs hm hy hy (h.mul h.bounded)
  intro K
  filter_upwards [h₁ (K+K),R.pos] with i hi hp
  rw [pair_self,Real.norm_of_nonneg (sq_nonneg _),Real.rpow_add hp] at hi
  change ‖‖emb (B i) (sample (B i) (Y i))‖‖ ≤ _
  rw [norm_norm]
  exact le_of_sq_le_sq (by rwa [sq (R.h i^K)]) (by positivity)


namespace Link
variable (H : Link R v S U V a δ B B' D F G r f) (M : LowMode R v S U a δ B D F α Y)
include H M

lemma normalized : Cost R true (fun i => 1 - mass B' (fun i => f*Y i) i ^ 2) := by
  have hm : ∀ᶠ i in R.l, ContinuousOn (Y i) (B i).d.closed :=
    M.event.mono fun _ hi => classical_cont hi.2.1
  have hg := hm.mono (fun i hi => (show ContinuousOn (1-f) (B i).d.closed from
    continuousOn_const.sub H.smooth.continuous.continuousOn).mul hi)
  have hq := hm.mono (fun i hi => H.smooth.continuous.continuousOn.mul hi)
  have h₁ := pair_small H.left.setup.data H.left.mem hg hm ((H.loss M).mul M.cost)
  have h₂ := pair_small H.left.setup.data H.left.mem hq hg ((H.loss M).mul_left (H.cut_cost M))
  refine (h₁.add h₂).congr ?_
  filter_upwards [M.event,H.support,H.symm.support] with i hi hs hs'
  have hu := classical_cont hi.2.1
  have hh := moved_cont hs H.smooth.continuous hu (B i).ok.isOpen
  dsimp only [mass]
  rw [← pair_self,mass_eq (B := B i) (B' := B' i) hs hs' hh,
    sample_loss (B i) H.smooth.continuous hu,map_sub,sub_apply,map_sub,sample_unit (B i) hi.2]
  ring

lemma quasi (K : ℝ) :
    ∀ᶠ i in R.l, Quasi (B' i) (R.h i) (G i) (α i) (f*Y i) (R.h i^K) := by
  have hc := (H.right.regular.and (H.transfer M)).mono fun i hi =>
    defect_cont (B' i) hi.1.1 hi.2.2 (α i)
  have he := mass_small H.right.setup.data H.right.mem hc (H.residual M)
  filter_upwards [H.right.regular,H.transfer M,H.normalized M K,he K]
    with i hr ht hn hi
  rw [Real.norm_of_nonneg (show 0 ≤ mass _ _ _ from norm_nonneg _)] at hi
  exact ⟨hr.1,ht.2,hn,hi⟩

end Link

end Corner.Travel
