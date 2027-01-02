module
public import Resonant.Physical.Tangency

@[expose] public noncomputable section
namespace Corner.Counting
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {A R K c a t : ℝ} {u z : E N} {S D : Set (E N)} {U : Family N}
    {f g φ : Field N} {n : ℕ}

/-- Packing along a single line, without changing variables on the hypersurface. -/
lemma translate_le (hS : IsCompact S) (u : E N) :
    ∃ C > 0, ∀ h > 0, ∀ D ⊆ S, MeasurableSet D →
      (∀ x ∈ D, ∀ t ≥ h, x + t • u ∉ D) → volume.real D ≤ C*h := by
  let L : Set (E N) := (fun w : E N × ℝ => w.1 - w.2 • u) '' (S ×ˢ Icc (0:ℝ) 1)
  have hL : IsCompact L := (hS.prod isCompact_Icc).image (by fun_prop)
  refine ⟨volume.real L+1,by positivity,fun h hh D hD hm hd => ?_⟩
  let m := ⌊1/h⌋₊
  let I := Finset.range (m+1)
  let T (j : ℕ) := (fun x : E N => x + (j*h) • u) ⁻¹' D
  have hsub : (⋃ j ∈ I, T j) ⊆ L := by
    refine iUnion₂_subset fun j hj x hx => ?_
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hut : (j:ℝ)*h ≤ 1 := (le_div_iff₀ hh).mp
      ((Nat.cast_le.mpr hj').trans (Nat.floor_le (by positivity)))
    exact ⟨(x + (j*h) • u, j*h),⟨hD hx,by dsimp; exact ⟨by positivity,hut⟩⟩,by simp⟩
  have dis (i j : ℕ) (hl : i < j) : Disjoint (T i) (T j) := by
    rw [disjoint_left]
    intro x hi hj
    have hg : h ≤ j*h-i*h := by
      have he : (i:ℝ) + 1 ≤ j := by exact_mod_cast hl
      nlinarith
    apply hd _ hi _ hg
    rw [sub_smul,show x + (i*h) • u + ((j*h) • u - (i*h) • u) = x + (j*h) • u by abel]
    exact hj
  have hp : (I : Set ℕ).PairwiseDisjoint T := by
    intro i _ j _ hn
    rcases lt_or_gt_of_ne hn with hl|hl
    · exact dis _ _ hl
    exact (dis _ _ hl).symm
  have he (i : ℕ) : volume (T i) = volume D := measure_preimage_add_right .. 
  have hc (i : ℕ) : volume.real (T i) = volume.real D := congrArg ENNReal.toReal (he i)
  have hb := measureReal_mono hsub (μ := volume) hL.measure_lt_top.ne
  rw [measureReal_biUnion_finset hp
    (fun j _ => hm.preimage (by fun_prop : Continuous (fun x : E N => x + (j*h) • u)).measurable)
    (fun j _ => (he j).trans_ne (ne_top_of_le_ne_top hS.measure_lt_top.ne (measure_mono hD)))] at hb
  simp only [hc,Finset.sum_const,I,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hb
  have hl := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (1/h)).le
    (measureReal_nonneg (μ := volume) (s := D))
  rw [div_mul_eq_mul_div,one_mul] at hl
  exact (div_le_iff₀ hh).mp ((hl.trans hb).trans (by linarith))


lemma along (hf : ContDiffAt ℝ ∞ f y) (hn : gradient f y ≠ 0) (hA : 0 < A) :
    ∃ u : E N, ∃ r > 0, ∀ x ∈ closedBall y r, ∀ t > (0:ℝ),
      x+t • u ∈ closedBall y r → 2*A*t < f (x+t • u) - f x := by
  let L := fderiv ℝ f y
  have hp : 0 < L (gradient f y) := Physical.grad_dir_pos hn
  let u := (4*A/L (gradient f y)) • gradient f y
  have hu : L u = 4*A := by
    rw [show u = _ • _ from rfl,map_smul,smul_eq_mul,div_mul_cancel₀ _ hp.ne']
  have ht : HasStrictFDerivAt f L y :=
    hf.hasStrictFDerivAt (hf.differentiableAt (by simp)).hasFDerivAt (by simp)
  let δ := A / (1+‖u‖)
  have hd : 0 < δ := by unfold δ; positivity
  have he := ht.isLittleO.def hd
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  refine ⟨u,r,hr,fun x hx t ht' hz => ?_⟩
  have hs := hb (a := (x+t • u,x)) (by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    exact ⟨hz,hx⟩)
  change ‖f (x+t • u) - f x - L (x+t • u-x)‖ ≤ δ*‖x+t • u-x‖ at hs
  rw [add_sub_cancel_left,map_smul,smul_eq_mul,hu,Real.norm_eq_abs,norm_smul,
    Real.norm_of_nonneg ht'.le] at hs
  have hy : δ * (1+‖u‖) = A := div_mul_cancel₀ _ (by positivity)
  nlinarith only [(abs_le.mp hs).1,congrArg (fun a => a*t) hy, mul_pos hd ht',mul_pos hA ht']

end Corner.Counting
