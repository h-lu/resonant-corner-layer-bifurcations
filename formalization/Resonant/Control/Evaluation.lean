module
public import Resonant.Control.Prefix

@[expose] public noncomputable section
namespace Corner.Control
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F G : Controls → X} {A : Controls → X →L[ℝ] Y} {U : Controls → Y}
  {a b c C K L h : ℝ} {H : ℕ → ℝ} {n i : ℕ}
  {f g : ℕ → Controls → X} {u : ℕ → Controls → Y} {T : ℕ → Controls → X →L[ℝ] Y}
open Pulse Directional
variable {r s : Controls} {t x y q p : ℝ} {I : Set ℝ} {hh : Down H}

variable {M : Controls → Line} {P : ℕ → Controls → Line}

def Drift (M : Controls → Line) (I : Set ℝ) (C : ℝ) :=
  ∀ r, Box r → ∀ x ∈ I, ∀ y ∈ I, |M r x - M r y| ≤ C*|x-y|

lemma Drift.joint (hd : Drift M I C)
    (hc : ∀ t ∈ I, ContinuousOn (fun r => M r t) cubeSet) : Target.evaluation M I := by
  rintro ⟨r,x⟩ ⟨hr,hx⟩
  let l := 𝓝[cubeSet ×ˢ I] (r,x)
  have ht : Tendsto Prod.fst l (𝓝[cubeSet] r) :=
    (continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun _ h => h.1)
  have hv : Tendsto (fun z : Controls × ℝ => z.2) l (𝓝 x) :=
    continuous_snd.continuousWithinAt
  have hz := (hv.sub_const x).abs.const_mul C
  rw [sub_self,abs_zero,mul_zero] at hz
  have he : Tendsto (fun z : Controls × ℝ => M z.1 z.2 - M z.1 x) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hz
    filter_upwards [show ∀ᶠ z in l, z ∈ cubeSet ×ˢ I from self_mem_nhdsWithin] with z h
    exact hd _ h.1 _ h.2 _ hx
  have h := he.add (((hc x hx) r hr).tendsto.comp ht)
  simpa only [zero_add,Function.comp_apply,sub_add_cancel] using! h

lemma Drift.approx (hd : Drift (fun r => deriv (M r)) I C) (hC : 0 ≤ C)
    (hs : ∀ r, Box r → ∀ t ∈ I, ContDiffAt ℝ ∞ (M r) t)
    (hr : Box r) (hh : 0 < h) (hi : Icc x (x+h) ⊆ I) :
    |deriv (M r) x - (M r (x+h) - M r x)/h| ≤ C*h := by
  have he : x < x+h := lt_add_of_pos_right _ hh
  obtain ⟨z,hz,h⟩ := exists_deriv_eq_slope (M r) he
    (fun _ ha => (hs r hr _ (hi ha)).continuousAt.continuousWithinAt)
    (fun _ ha => ((hs r hr _ (hi (Ioo_subset_Icc_self ha))).differentiableAt
      (by simp)).differentiableWithinAt)
  rw [add_sub_cancel_left] at h
  rw [← h]
  refine (hd r hr x (hi (left_mem_Icc.mpr he.le)) z
    (hi (Ioo_subset_Icc_self hz))).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hz.1)]
  exact (sub_le_iff_le_add'.mpr hz.2.le)

lemma interval_drift (ha : Interval hh p P) (n : ℕ) :
    ∀ᶠ i in atTop, ∃ C > (0:ℝ),
      Drift (fun r => iteratedDeriv n (P i r)) (timeBox (H i) p) C := by
  obtain ⟨C,hC,h⟩ := ha.drift n
  filter_upwards [h] with i hi
  have hp := hh.1 i
  exact ⟨1+C*H i^(-C),by positivity,fun r hr x hx y hy =>
    (Bound.real.mp (hi _ hx _ hy) r hr).1⟩



lemma Drift.slope (hd : Drift (fun r => deriv (M r)) (Icc (-b) b) C) (hC : 0 < C)
    (hs : ∀ r, Box r → ∀ t ∈ Icc (-b) b, ContDiffAt ℝ ∞ (M r) t)
    (hc : ∀ t ∈ Icc (-b) b, ContinuousOn (fun r => M r t) cubeSet)
    (hx : x ∈ Ioo (-b) b) : ContinuousOn (fun r => deriv (M r) x) cubeSet := by
  intro r hr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨h,h₁,h₂⟩ := exists_between (lt_min (sub_pos.mpr hx.2)
    (div_pos (by positivity : 0 < ε/3) hC))
  have ht := lt_min_iff.mp h₂
  have ha : x+h < b := by linarith only [ht.1]
  have hb := Icc_subset_Icc hx.1.le ha.le
  have hu : x+h ∈ Icc (-b) b := ⟨hx.1.le.trans (by linarith only [h₁]),ha.le⟩
  have hv := ((hc _ hu).sub (hc _ (Ioo_subset_Icc_self hx))).div_const h
  have he := Metric.tendsto_nhds.mp (hv r hr).tendsto (ε/3) (by positivity)
  filter_upwards [he,self_mem_nhdsWithin] with s he hs'
  have hc' := (mul_comm C h).trans_lt ((lt_div_iff₀ hC).mp ht.2)
  rw [Real.dist_eq] at he ⊢
  have h₃ := (hd.approx hC.le hs hs' h₁ hb).trans_lt hc'
  have h₄ := (hd.approx hC.le hs hr h₁ hb).trans_lt hc'
  have h₅ := abs_sub_le (deriv (M s) x) ((M s (x+h)-M s x)/h) (deriv (M r) x)
  have h₆ := abs_sub_le ((M s (x+h)-M s x)/h) ((M r (x+h)-M r x)/h) (deriv (M r) x)
  rw [abs_sub_comm (deriv (M r) x)] at h₄
  simp only [Pi.sub_apply] at he
  linarith only [he,h₃,h₄,h₅,h₆]



lemma Drift.restrict (hd : Drift M I C) {J : Set ℝ} (h : J ⊆ I) : Drift M J C :=
  fun r hr x hx y hy => hd r hr x (h hx) y (h hy)

theorem Interval.continuous (ha : Interval hh p P) (hq : p < q)
    (hc : ∀ᶠ i in atTop, ∀ t ∈ timeBox (H i) p, ContinuousOn (fun r => P i r t) cubeSet) :
    ∀ᶠ i in atTop, Target.evaluation (P i) (timeBox (H i) q) ∧
      Target.evaluation (fun r => deriv (P i r)) (timeBox (H i) q) := by
  filter_upwards [interval_drift ha 0,interval_drift ha 1,ha.regular,hc,
    hh.2.2.eventually (gt_mem_nhds zero_lt_one)] with i hi hj hk hc' hu
  obtain ⟨C,_,h₁⟩ := hi
  obtain ⟨D,hD,h₂⟩ := hj
  simp only [iteratedDeriv_zero,iteratedDeriv_one] at h₁ h₂
  have he := Real.rpow_lt_rpow_of_exponent_gt (hh.1 i) (show H i < 1 from hu) hq
  have hs : timeBox (H i) q ⊆ Ioo (-(H i^p)) (H i^p) := Icc_subset_Ioo (neg_lt_neg he) he
  have ht : timeBox (H i) q ⊆ timeBox (H i) p := hs.trans Ioo_subset_Icc_self
  have hr (r : Controls) (h : Box r) : ∀ t ∈ timeBox (H i) p, ContDiffAt ℝ ∞ (P i r) t := by
    simpa only [FiniteMean.move_zero] using (hk r r h h).self_of_nhds
  exact ⟨(h₁.restrict ht).joint fun t h => hc' t (ht h),
    (h₂.restrict ht).joint fun _ h => h₂.slope hD hr hc' (hs h)⟩


end Corner.Control
