module
public import Resonant.GrowthJets.Interpolate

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

lemma fixed_tower (hs : SmoothCompactData S) (hb : ∀ᶠ i in R.l, (B i).d ∈ S)
    (hf : ContDiff ℝ ∞ f) (k : ℕ) : Tower R false B (fun _ => f) k := by
  refine ⟨Eventually.of_forall fun _ _ _ => hf.contDiffAt,fun j _ => ?_⟩
  have he := Travel.fixed hs hb (Eventually.of_forall fun _ => Subset.rfl)
    (hf.continuous_iteratedFDeriv (by simp : (j:ℕ∞ω) ≤ ∞)).norm
  refine Cost.of_le he ?_
  exact Eventually.of_forall fun _ => by simp only [eval,norm_norm,le_refl]

lemma cut_tower (H : Link R v S U V a δ B B' D F G r f)
    (M : LowMode R v S U a δ B D F α Y) (k : ℕ) :
    Tower R false B' (fun i => f*Y i) k := by
  have ht := (fixed_tower H.left.setup.data H.left.mem H.smooth k).mul (mode_tower M k)
  refine ⟨(H.transfer M).mono fun _ hi _ _ => hi.1.contDiffAt,fun j hj => ?_⟩
  obtain ⟨L,_,he⟩ := ht.envelope
  refine Cost.of_le (Rate.power _ (-L)) (over_iff.mpr ?_)
  filter_upwards [he,represented M,H.support,R.pos] with i hi hr hs hp x hx
  change ‖iteratedFDeriv ℝ j (f * Y i) x‖ ≤ R.h i ^ (-L)
  by_cases hx' : x ∈ (B i).d.Ω
  · have hh : f*Y i =ᶠ[𝓝 x] f*regularize B Y i := by
      filter_upwards [(B i).ok.isOpen.eventually_mem hx'] with y hy
      simp only [Pi.mul_apply,hr.2.1 (subset_closure hy)]
    rw [(hh.iteratedFDeriv ℝ j).eq_of_nhds]
    exact hi j hj x (subset_closure hx')
  rw [((zero_near hs hx' (Y i)).iteratedFDeriv ℝ j).eq_of_nhds]
  by_cases hj' : j = 0
  · rw [hj',norm_iteratedFDeriv_zero,Pi.zero_apply,norm_zero]; positivity
  rw [show (0 : Field N) = fun _ => 0 from rfl,iteratedFDeriv_const_of_ne hj',Pi.zero_apply,
    norm_zero]
  positivity

lemma exterior_cut {a' : ℝ} (M : LowMode R v S U a δ B D F α Y)
    (hb : b < r) (ha : 0 < a') (hf : ContDiff ℝ ∞ f)
    (ht : ∀ᶠ i in R.l, SliceCut (B i).d (D i) a' b f) (k : ℕ) (K : ℝ) :
    ∀ᶠ i in R.l, SpatialBound ((B i).d.Ω \ tube B D r i) (Y i) k (R.h i ^ K) := by
  let W := fun i => (1-f)*regularize B Y i
  have hj (j : ℕ) : Tower R false B W j :=
    (fixed_tower M.trial.setup.data M.trial.mem (contDiff_const.sub hf) j).mul (mode_tower M j)
  have hh : Bound R true (closed B) W := by
    refine rapidly.mpr fun L => ?_
    filter_upwards [ht,rapidly.mp (M.off ha) L,represented M,R.pos] with i ht hi he hp x hx
    simp only [W,Pi.mul_apply,← he.2.1 hx,abs_mul]
    by_cases h : x ∈ tube B D a' i
    · rw [Pi.sub_apply,Pi.one_apply,ht.on _ (band_sub le_rfl h),sub_self,abs_zero,zero_mul]
      positivity
    exact (mul_le_of_le_one_left (abs_nonneg _) (ht.excess x)).trans (hi _ ⟨hx,h⟩)
  filter_upwards [(interpolate M.trial.setup.data M.trial.mem hj hh k).spatial K,
    ht,represented M] with i hi ht he x hx
  have hz : Y i =ᶠ[𝓝 x] W i := by
    filter_upwards [ht.off (fun h => hx.2 (strip_sub hb h)),
      (B i).ok.isOpen.eventually_mem hx.1] with z hz hz'
    simp [W,hz,he.2.1 (subset_closure hz')]
  rw [(hz.iteratedFDeriv ℝ k).eq_of_nhds]
  exact hi _ (subset_closure hx.1)

end Corner.GrowthJets
