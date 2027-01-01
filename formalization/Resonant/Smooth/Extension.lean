module
public import Resonant.Smooth.Face

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
open Blocks
namespace Face
variable {H : Face A} {f : A → ℝ} {x : A}


def extend (H : Face A) (k : ℕ) (f : A → ℝ) (x : A) :=
  if 0 ≤ H.L x then f x else ∑' i, Blocks.weight k i * f (H.T i x)

lemma ext_above (k : ℕ) (f : A → ℝ) (hx : x ∈ H.above) :
    H.extend k f x = f x := ite_eq_left hx

lemma ext_below (k : ℕ) (f : A → ℝ) (hx : x ∈ H.below) :
    H.extend k f x = ∑' i, Blocks.weight k i * f (H.T i x) := by
  rcases lt_or_eq_of_le (show H.L x ≤ 0 from hx) with h|h
  · exact ite_eq_right h.not_ge
  · simp only [extend,h,le_refl,ite_true,H.T_seam _ h,tsum_mul_right,moments,one_mul]

lemma ext_cont (hf : ContinuousOn f H.above) (hc : HasCompactSupport f) (k) :
    Continuous (H.extend k f) := by
  obtain ⟨C,hC⟩ := (hc.isCompact.inter_right H.above_closed).exists_bound_of_continuousOn
    (hf.mono inter_subset_right)
  have hb (x) (hx : x ∈ H.above) : ‖f x‖ ≤ max C 0 := by
    by_cases h : x ∈ tsupport f
    · exact (hC _ ⟨h,hx⟩).trans (le_max_left ..)
    · simp [image_eq_zero_of_notMem_tsupport h]
  rw [← continuousOn_univ,← H.cover]
  apply ContinuousOn.union_of_isClosed (hf.congr (fun _ hx => ext_above _ _ hx)) _
    H.above_closed H.below_closed
  refine (continuousOn_tsum (f := fun i x => Blocks.weight k i * f (H.T i x))
    (fun i => continuousOn_const.mul (hf.comp (H.T i).continuous.continuousOn (H.maps i)))
    ((absolute k).mul_right (max C 0)) ?_).congr (fun _ hx => ext_below _ _ hx)
  intro i x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _ (H.maps _ hx)) (norm_nonneg _)

/-- Below the plane only a finite initial segment is active in a
neighbourhood of each point, simultaneously for all derivative orders. -/
lemma tail (hc : HasCompactSupport f) (hx : x ∈ H.neg) :
    ∃ s : Finset Index, ∀ᶠ y in 𝓝 x, ∀ i ∉ s, H.T i y ∉ tsupport f := by
  obtain ⟨C,hC⟩ := hc.isCompact.exists_bound_of_continuousOn H.L.continuous.continuousOn
  have hx' : H.L x < 0 := hx
  obtain ⟨m,hm⟩ := exists_nat_gt (C / (-H.L x / 2))
  rw [div_lt_iff₀ (by linarith)] at hm
  refine ⟨initial m,?_⟩
  filter_upwards [H.L.continuous.continuousAt.eventually
    (gt_mem_nhds (show H.L x < H.L x/2 by linarith))] with y hy i hi ht
  have hi' : (m:ℝ) ≤ (i.1:ℝ) := by exact_mod_cast le_of_not_gt (mt (initial_iff m i).mpr hi)
  have hr : -(rate i) ≥ (m:ℝ) := by linarith [rate_bound i]
  have hy' : -H.L x/2 ≤ -H.L y := by change H.L y < _ at hy; linarith
  have hh := hm.trans_le (mul_le_mul hr hy' (by linarith) (neg_nonneg.mpr (rate_neg i).le))
  have ha := hC _ ht
  rw [H.T_L,Real.norm_eq_abs] at ha
  rw [neg_mul_neg] at hh
  exact (hh.trans_le (le_abs_self _)).not_ge ha

lemma finite (k : ℕ) (hx : x ∈ H.neg) {s : Finset Index}
    (ht : ∀ i ∉ s, H.T i x ∉ tsupport f) :
    H.extend k f x = ∑ i ∈ s, Blocks.weight k i * f (H.T i x) := by
  rw [ext_below k _ (show x ∈ H.below from le_of_lt (show H.L x < 0 from hx))]
  exact tsum_eq_sum fun i hi => by simp [image_eq_zero_of_notMem_tsupport (ht i hi)]

end Face

end Corner.Up

