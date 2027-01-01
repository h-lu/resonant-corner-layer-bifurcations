module
public import Resonant.GrowthJets.Cutoff

@[expose] public noncomputable section
namespace Corner.GrowthJets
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
open Travel
variable {b₀ : Bool} {A : ι → Field N}

lemma exterior_one (M : LowMode R v S U a δ B D F α Y)
    (hr : 0 < r) (hf : ContDiff ℝ ∞ f) (k : ℕ) (K : ℝ) :
    ∀ᶠ i in R.l, SliceCut (B i).d (D i) (r/4) (r/2) f →
      SpatialBound ((B i).d.Ω \ tube B D r i) (Y i) k (R.h i ^ K) := by
  let A := fun i => {_u : Unit | SliceCut (B i).d (D i) (r/4) (r/2) f}
  have h : LowMode (across R A) v S U a δ (B ∘ Prod.fst) (D ∘ Prod.fst) (F ∘ Prod.fst)
      (α ∘ Prod.fst) (Y ∘ Prod.fst) :=
    ⟨M.trial.across A,(range_fst R A).eventually M.event⟩
  have ht : ∀ᶠ p in (across R A).l, SliceCut (B p.1).d (D p.1) (r/4) (r/2) f :=
    over_iff.mpr (Eventually.of_forall fun _ _ hi => hi)
  filter_upwards [over_iff.mp (exterior_cut h (half_lt_self hr) (by positivity) hf ht k K)]
    with i hi hf
  exact hi () hf

lemma exterior (M : LowMode R v S U a δ B D F α Y)
    (hr : 0 < r) (hR : ∀ᶠ i in R.l, 4*r < (B i).d.r₀) (k : ℕ) (K : ℝ) :
    ∀ᶠ i in R.l, SpatialBound ((B i).d.Ω \ tube B D r i) (Y i) k (R.h i ^ K) := by
  obtain ⟨A,hA,ha,he⟩ := finite_cuts M.trial.setup.data (by positivity : 0 < r/4)
    (by linarith : r/4 < r/2)
  filter_upwards [(eventually_all_finite hA).mpr (fun f hf => exterior_one M hr (ha f hf) k K),
    M.trial.mem,M.trial.label,hR] with i hi hm hl hr'
  obtain ⟨f,hf,ht⟩ := he _ hm (by linarith) (D i) hl
  exact hi f hf ht

variable (H : Joined R v S U V a δ B B' D F G r f L I α β Y W)
include H

abbrev gapField (B B' : ι → Base N) (D : ι → Set (E N)) (r : ℝ) (f : Field N)
    (Y W : ι → Field N) :=
  fun i => f*Y i - sign B D r Y W i • regularize B' W i

lemma gap_small : Bound R true (closed B') (gapField B B' D r f Y W) := by
  refine rapidly.mpr fun K => ?_
  filter_upwards [H.link.tubes,H.link.cut,H.link.support,represented H.right,
    rapidly.mp H.small K,rapidly.mp (H.left.off H.link.pos) (K+1),
    rapidly.mp (H.right.off H.link.pos) (K+1),R.pos,
    R.down.eventually (small_product 2 one_pos)] with i he hf hs hw hi hl hr hp ht x hx
  simp only [gapField,Pi.sub_apply,Pi.smul_apply,← hw.2.1 hx]
  by_cases hb : x ∈ tube B D r i
  · rw [Pi.mul_apply,hf.on _ (band_sub le_rfl hb),one_mul]
    exact hi _ hb
  have hg : |(f*Y i) x| ≤ R.h i^(K+1) := by
    rw [Pi.mul_apply]
    by_cases hx' : x ∈ (B i).d.Ω
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf.abs _)).trans
        (hl _ ⟨subset_closure hx',hb⟩)
    rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx'),zero_mul,abs_zero]
    positivity
  rw [he] at hb
  refine (abs_sub ..).trans ?_
  rw [smul_eq_mul,abs_mul,sign,sign_abs,one_mul]
  have hh := hr _ ⟨hx,hb⟩
  rw [Real.rpow_add_one hp.ne'] at hg hh
  linarith [mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hp.le K)]

end Corner.GrowthJets
