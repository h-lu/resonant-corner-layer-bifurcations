module
public import Resonant.Variation.Schwarz

/-! Choice of the window uses only orders zero and one. All higher
orders later use this same window, with their own tail indices. -/
@[expose] public noncomputable section
namespace Corner.Variation
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real ComplexConjugate
set_option autoImplicit false
variable {f : ℂ → ℂ} {x w : ℂ} {r R : ℝ}
variable {t a d h C : ℝ} {g : ℝ → ℂ} {F : ℝ → ℂ → ℂ}
variable {I : Set ℝ} {m : Line}
variable {ι : Type} {H : ℕ → ℝ} {S : ℕ → Set ℝ} {p b P₀ : ℝ}
    {μ : ℕ → ι → VarLevel} {M : ℕ → ι → VarMinimum}
variable {A : ℕ → ℝ} {q : ℝ}

lemma down_scale (hH : Down H) : Scale atTop H := by
  filter_upwards [eventually_small hH] with i hi
  exact ⟨hH.1 _,hi⟩

lemma Growth.tiny (hA : Growth atTop H A) (hH : Down H) :
    ∀ᶠ q : ℝ in atTop, ∀ ε > (0:ℝ), ∀ᶠ i in atTop, A i*(H i)^q < ε := by
  obtain ⟨c,hc,b,h⟩ := hA
  filter_upwards [eventually_gt_atTop (-b)] with q hq ε he
  have hp : 0 < b+q := by linarith
  have hlim : Tendsto (fun i => c*(H i)^(b+q)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne',mul_zero] using (hH.2.2.rpow_const
      (p := b+q) (.inr hp.le)).const_mul c
  filter_upwards [h,hlim.eventually (gt_mem_nhds he)] with i hi hi'
  refine (mul_le_mul_of_nonneg_right hi.2 (Real.rpow_nonneg (hH.1 i).le q)).trans_lt ?_
  rw [mul_assoc,← Real.rpow_add (hH.1 i)]
  exact hi'

lemma flat_tiny (hA : Growth atTop H A) (hH : Down H) (h : AnalyticBounds H p b μ M) :
    ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ j a, |a| < 1 → A i * |M i j a 0| < ε := by
  obtain ⟨K,hK,hk⟩ := ((eventually_gt_atTop (0:ℝ)).and (hA.tiny hH)).exists
  obtain ⟨C,hC,hc⟩ := h.2.2.1 K hK
  obtain ⟨_,_,_,hA⟩ := hA
  intro ε he
  filter_upwards [hA,hk (ε/C) (by positivity),hc] with i hi ht hu j a ha
  have h₀ := (le_add_of_nonneg_right (abs_nonneg _)).trans (hu j a ha)
  refine (mul_le_mul_of_nonneg_left h₀ hi.1).trans_lt ?_
  rw [mul_left_comm,← mul_div_cancel₀ ε hC.ne']
  exact mul_lt_mul_of_pos_left ht hC

def smallWindow (H : ℕ → ℝ) (q : ℝ) (i : ℕ) : Set ℝ := {t | |t| < (H i)^q}

lemma smallWindow_open (i) : IsOpen (smallWindow H q i) :=
  isOpen_lt continuous_abs continuous_const

lemma smallWindow_sub (hH : Down H) (hq : p ≤ q) :
    ∀ᶠ i in atTop, ∀ t ∈ smallWindow H q i, |t| ≤ (H i)^p := by
  filter_upwards [eventually_small hH] with i hi t ht
  exact le_trans (le_of_lt ht) (Real.rpow_le_rpow_of_exponent_ge (hH.1 i) hi hq)

lemma closed_sub (hH : Down H) (hq : q < P₀) :
    ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ (H i)^P₀ → t ∈ smallWindow H q i := by
  filter_upwards [hH.2.2.eventually (gt_mem_nhds zero_lt_one)] with i hi t ht
  exact ht.trans_lt (Real.rpow_lt_rpow_of_exponent_gt (hH.1 i) hi hq)

structure Estimates (F : ℝ → ℂ → ℂ) (m : Line) (r R B D : ℝ) : Prop where
  disk : ∀ t, |t| ≤ r → DiskAt F m t R
  value : ∀ t, |t| ≤ r → ∀ z, ‖z‖ < R → ‖F t z‖ ≤ B
  minimum : ∀ t, |t| ≤ r → |deriv m t| ≤ D
  slope : ∀ t, |t| ≤ r → ∀ z, ‖z‖ < R → ‖deriv (fun u => F u z) t‖ ≤ D

lemma estimates (hH : Down H) (h : AnalyticBounds H p b μ M) :
    ∃ B D : ℕ → ℝ, Growth atTop H B ∧ Growth atTop H D ∧
      ∀ᶠ i in atTop, ∀ j a, |a| < 1 →
        Estimates (μ i j a) (M i j a) ((H i)^p) ((H i)^b) (B i) (D i) := by
  obtain ⟨B,hB,hb⟩ := h.2.1 0
  obtain ⟨D,hD,hd⟩ := h.2.1 1
  refine ⟨fun i => B*(H i)^(-B),fun i => D*(H i)^(-D),?_,?_,?_⟩
  · exact Growth.power (down_scale hH) hB (-B)
  · exact Growth.power (down_scale hH) hD (-D)
  filter_upwards [h.1,hb,hd] with i hh hv hs j a ha
  refine ⟨hh j a ha,fun t ht z hz => ?_,fun t ht => ?_,fun t ht z hz => ?_⟩
  · simpa using ((hv j a ha t ht).2 z hz).2.1
  · simpa using (hs j a ha t ht).1.2.1
  · simpa using ((hs j a ha t ht).2 z hz).2.1

def loss (R B : ℝ) := 8/R^2 + 2*(B/R)/R^2
def rate (R B D : ℝ) := loss R B * D + D/R

lemma growth_loss (hH : Down H) (b : ℝ) {B D : ℕ → ℝ}
    (hB : Growth atTop H B) (hD : Growth atTop H D) :
    Growth atTop H (fun i => loss ((H i)^b) (B i)) ∧
    Growth atTop H (fun i => rate ((H i)^b) (B i) (D i)) := by
  have hs := down_scale hH
  have hr : Growth atTop H (fun i => ((H i)^b)⁻¹) := by
    refine ⟨1,one_pos,-b,Eventually.of_forall fun i => ?_⟩
    rw [Real.rpow_neg (hH.1 _).le,one_mul]
    exact ⟨inv_nonneg.mpr (Real.rpow_nonneg (hH.1 _).le _),le_rfl⟩
  have hr2 : Growth atTop H (fun i => (((H i)^b)^2)⁻¹) := by
    simpa only [sq,mul_inv_rev] using hr.mul hr hs
  have h : Growth atTop H (fun i => loss ((H i)^b) (B i)) := by
    unfold loss
    simp only [div_eq_mul_inv]
    exact ((Growth.const (by norm_num : (0:ℝ) ≤ 8)).mul hr2 hs).add
      (((Growth.const (by norm_num : (0:ℝ) ≤ 2)).mul (hB.mul hr hs) hs).mul hr2 hs) hs
  refine ⟨h,?_⟩
  simp only [rate,div_eq_mul_inv]
  exact (h.mul hD hs).add (hD.mul hr hs) hs

end Corner.Variation
