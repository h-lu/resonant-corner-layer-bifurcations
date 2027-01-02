module
public import Resonant.TimeJet.Remainder

@[expose] public noncomputable section
namespace Corner.TimeJet
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
open Away Isolate RankOne Directional
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {t h a b c C K L P p : ℝ} {I : Set ℝ} {m : ℝ → ℝ → X} {u v w : ℝ → X}
  {ι : Type} {R : Regime ι} {G : ι → ℝ → ℝ → X} {F : ι → ℝ → X} {n k : ℕ}

/-- The time interval can be reduced by any fixed factor. It retains its exponent. -/
def Interior (R : Regime ι) (p : ℝ) (G : ι → ℝ → ℝ → X) :=
  ∀ a ∈ Ioo (0:ℝ) 1, ∀ K : ℝ, ∀ᶠ i in R.l, ∀ t : ℝ, |t| ≤ a * R.h i^p →
    ‖deriv (fun v => G i v t) 0‖ ≤ R.h i ^ K

lemma begin_interior
    (h : Cost (during R p) true (fun z => deriv (fun a => G z.1 a z.2) 0)) :
    Interior R p G := by
  intro a ha K
  filter_upwards [R.pos,over_iff.mp (h K)] with i hi he t ht
  exact he t (abs_le.mp (ht.trans (mul_le_of_le_one_left (Real.rpow_nonneg hi.le _) ha.2.le)))

lemma advance (h : Tame R p 2 G) (hu : Interior R p G) :
    Interior R p (fun i a => deriv (G i a)) := by
  intro a ha K
  obtain ⟨b,hab,hb⟩ := exists_between ha.2
  obtain ⟨C,hC,hc⟩ := Variation.Growth.finish h.next.next.base.var (during R p).scale
  obtain ⟨P,hP⟩ := margins R p K C hC hab
  filter_upwards [R.pos,h.reg,h.base.first,h.next.base.first,h.next.next.base.first,
    over_iff.mp hc,hP,hu b ⟨ha.1.trans hab,hb⟩ (P+K+1)] with i hi hr h₀ h₁ h₂ hc hp he t ht
  have hf := Real.rpow_pos_of_pos hi P
  have hl := Real.rpow_pos_of_pos hi p
  have h₃ : |t| ≤ b * R.h i^p := ht.trans (mul_le_mul_of_nonneg_right hab.le hl.le)
  have h₄ : |t + R.h i^P| ≤ b * R.h i^p := by
    rw [abs_le] at h₃ ht ⊢
    constructor <;> linarith only [ht.1,ht.2,h₃.1,hp.1,hf]
  have h₅ : Icc t (t+R.h i^P) ⊆ times R p i := by
    have he := mul_le_of_le_one_left hl.le hb.le
    exact Icc_subset_Icc (abs_le.mp (h₃.trans he)).1 (abs_le.mp (h₄.trans he)).2
  have h₆ := estimate (C := C*R.h i^(-C)) (m := G i) hf h₅ hr h₀ h₁ h₂ (fun s hs => hc s hs)
    (he _ h₃) (he _ h₄)
  exact (mul_le_mul_iff_right₀ hf).mp (h₆.trans hp.2)

lemma layers (h : ∀ n, Tame R p n G) (n k : ℕ) :
    Tame R p k (fun i a => iteratedDeriv n (G i a)) := by
  induction n generalizing k with
  | zero => simpa only [iteratedDeriv_zero] using! h k
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    exact (ih (k+1)).next

theorem all_orders (h : ∀ n, Tame R p n G)
    (h₀ : Cost (during R p) true (fun z => deriv (fun a => G z.1 a z.2) 0)) (n : ℕ) :
    Interior R p (fun i a => iteratedDeriv n (G i a)) := by
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact begin_interior h₀
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    exact advance (layers h n 2) ih


def keep (R : Regime ι) (p : ℝ) (l : ℕ) (i : ι) :=
  {t : ℝ | |t| ≤ R.h i^p / (if l = 0 then 1 else 2)}

abbrev strip (R : Regime ι) (p : ℝ) (l : ℕ) := across R (keep R p l)

lemma keep_mem {i : ι} (ht : t ∈ keep R p n i) :
    t ∈ times R p i := by
  apply abs_le.mp
  simp only [keep,mem_ofPred_eq] at ht
  split at ht
  · rwa [div_one] at ht
  · linarith only [ht,abs_nonneg t]

lemma smaller (R : Regime ι) (p : ℝ) (n : ℕ) :
    Tendsto id (strip R p n).l (during R p).l := by
  intro S hS
  have h : ∀ᶠ z in (during R p).l, z ∈ S := hS
  exact over_iff.mpr ((over_iff.mp h).mono fun _ hi t ht => hi t (keep_mem ht))

theorem rapid (h : ∀ n, Tame R p n G)
    (h₀ : Cost (during R p) true (fun z => deriv (fun a => G z.1 a z.2) 0)) (n : ℕ) :
    Cost (strip R p n) true
      (fun z => deriv (fun a => iteratedDeriv n (G z.1 a) z.2) 0) := by
  by_cases he : n = 0
  · simp only [he,iteratedDeriv_zero]
    exact RankOne.pull h₀ (smaller R p 0) (fun _ => rfl)
  intro K
  apply over_iff.mpr
  filter_upwards [all_orders h h₀ n (1/2) (by constructor <;> norm_num) K] with i hi t ht
  apply hi
  simpa only [keep,mem_ofPred_eq,ite_eq_right he,div_eq_inv_mul,mul_one] using ht


end Corner.TimeJet
