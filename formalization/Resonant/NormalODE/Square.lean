module
public import Resonant.NormalODE.Bootstrap

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G U : X → Line} {σ t s : ℝ}
    {m n : ℤ} {i j k l : ℕ} {p q : X → ℝ} {u f V : Line}


open Tangential.LineForm

def major (s : ℝ) := (1+|s|)^(-1:ℤ)

lemma major_pos (s : ℝ) : 0 < major s := by unfold major; positivity

lemma major_cont : Continuous major := by
  unfold major
  simp only [zpow_neg_one]
  exact (continuous_const.add continuous_id'.abs).inv₀ fun s => (by positivity : 0 < 1+|s|).ne'

lemma major_mem : MemLp major 2 volume := by
  have hm := major_cont
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have hi := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
  have eq (s : ℝ) : major s ^ 2 = (1+‖s‖)^(-(2:ℝ)) := by
    rw [major,zpow_neg_one,Real.norm_eq_abs,Real.rpow_neg (by positivity),
      Real.rpow_two,inv_pow]
  simpa only [eq] using hi

lemma Bound.mem (h : Bound O (-1) F) (hx : x ∈ O) : MemLp (F x) 2 volume := by
  obtain ⟨C,_,hc⟩ := h.weight (singleton_subset_iff.mpr hx) isCompact_singleton
  exact (major_mem.const_mul C).mono' (h.reg.slice hx).continuous.aestronglyMeasurable
    (Eventually.of_forall fun s => hc _ rfl s)

lemma shifted_symbol (hV : Matched V) (hp : ∀ x ∈ O, ContDiffAt ℝ ∞ p x)
    (ho : IsOpen O) : Both O 1 (shifted V p) := by
  intro σ hσ
  have ht : Tail (fun t => V t - |t|) := Decay.correction_tail hV.transfer hV.even
  have hv := (base_tail O hV.smooth ht hσ 1).plus (cap_symbol O hσ 1) ho
  have hv' : Symbol O σ 1 (fun _ => V) :=
    hv.congr ho fun x _ => (sub_add_cancel ..).symm
  have hc : Symbol O σ 1 (fun _ => fun _ => 1) := by
    have h : Symbol O σ 0 (fun _ => fun _ => 1) := by
      intro j
      cases j with
      | zero =>
        rw [rd_zero,Nat.cast_zero,sub_zero]
        exact free (f := fun _ => 1) contDiff_const ⟨1,one_pos,by simp⟩
      | succ j =>
        rw [show rd (fun _ : X => fun _ => 1) (j+1) = 0 by ext; simp [rd,iteratedDeriv_succ']]
        exact zero ..
    exact h.mono (by decide)
  refine ((hv'.by_coeff (p := fun _ => 2) (fun _ _ => contDiffAt_const) ho).plus
    (hc.by_coeff hp ho) ho).congr ho fun x _ => ?_
  ext s
  simp [coeff,shifted]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma normal_equation (h : ∀ x ∈ O, ∀ s, A V (U x) s + p x * U x s = F x s) :
    Equation O (shifted V p) F U := by
  intro x hx
  ext s
  specialize h x hx s
  simp only [A] at h
  simp only [rd,shifted,Pi.sub_apply,Pi.mul_apply]
  linarith

lemma poly_zero (hV : Matched V) (hn : ¬ ∃ w, LineMode V (-0) w)
    (hs : ContDiff ℝ 2 u) (hu : PolynomialGrowth u) (he : ∀ t, A V u t = 0) : u = 0 := by
  have hr : ∀ σ, Side σ → Rises (univ : Set ℝ) σ (shifted V (fun _ => 0)) :=
    fun _ hσ => shifted_rises hV (fun _ _ => contDiffAt_const) hσ
  have hb (σ) (hσ : Side σ) : ∃ C > 0, ∀ᶠ t : ℝ in atTop, |u (σ*t)| ≤ C*t^(-1:ℤ) := by
    obtain ⟨R,hR⟩ := eventually_atTop.mp
      ((step_compare (-1)).and (hr σ hσ {0} (subset_univ _) isCompact_singleton))
    have hR0 : 0 < R := by linarith [(hR R le_rfl).1.1]
    let C := |u (σ*R)| / R^(-1:ℤ) + 1
    have hC : 0 < C := by unfold C; positivity
    refine ⟨C,hC,?_⟩
    filter_upwards [eventually_ge_atTop R] with t ht
    apply amplitude (m := -1) (V := fun s => 2*V s) (f := 0) hs hu hC
      ((div_le_iff₀ (by positivity)).mp (by unfold C; linarith)) hσ
      (fun t h => (hR _ h).1) _ _ _ ht
    · intro s
      have hs := he s
      unfold A at hs
      simp only [Pi.zero_apply,sub_zero]
      linarith
    · intro s h
      simpa [shifted] using (hR s h).2 0 rfl
    · intro s _
      simp [hC.le]
  have hi : MemLp u 2 volume := by
    obtain ⟨C,hC,h₁⟩ := hb 1 (Or.inr rfl)
    obtain ⟨D,hD,h₂⟩ := hb (-1) (Or.inl rfl)
    obtain ⟨R,hR⟩ := eventually_atTop.mp ((h₁.and h₂).and (eventually_ge_atTop 1))
    obtain ⟨B,hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      (hs.continuous.div major_cont
        (fun s => (major_pos s).ne')).continuousOn
    refine (major_mem.const_mul (max B (2*(C+D)))).mono' hs.continuous.aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    change |u s| ≤ max B (2*(C+D)) * major s
    rw [← div_le_iff₀ (major_pos s)]
    rcases le_total |s| R with h|h
    · have hb := hB s (abs_le.mp h)
      rw [Real.norm_eq_abs,Pi.div_apply,abs_div,abs_of_pos (major_pos _)] at hb
      exact hb.trans (le_max_left _ _)
    have h1 := (hR _ h).2
    have h0 := zero_lt_one.trans_le h1
    have hh : |u s| ≤ (C+D) * |s|^(-1:ℤ) := by
      rcases le_total 0 s with h'|h'
      · exact (by simpa [abs_of_nonneg h'] using (hR _ h).1.1 : |u s| ≤ C*|s|^(-1:ℤ)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      · exact (by simpa [abs_of_nonpos h'] using (hR _ h).1.2 : |u s| ≤ D*|s|^(-1:ℤ)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    refine le_trans ((div_le_iff₀ (major_pos s)).mpr (hh.trans ?_)) (le_max_right _ _)
    rw [major,zpow_neg_one,zpow_neg_one,← div_eq_mul_inv,← div_eq_mul_inv,
      div_le_div_iff₀ h0 (by positivity)]
    nlinarith
  by_contra h
  obtain ⟨_,_,hw⟩ := normalized_mode hs hi.integrable_sq (V := V) (b := -0)
    (fun t => by simp [he]) h
  exact hn ⟨_,hw⟩

end Corner.NormalODE
