module
public import Resonant.Pulse.Fixed

@[expose] public noncomputable section
namespace Corner.Pulse
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y : E N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c h r s t C ε L A : ℝ} {H : ℕ → ℝ}
  {v : Normal} {U V : Family N} {f g u w χ η : Line} {q : Field N}
  {ι : Type} {l : Filter ι}


variable {F : ℕ → Code → Controls → ℝ × ℝ} {m : ℕ → Code → ℝ}
  {z : Code} {x₀ x₁ : Controls} {Q : Controls → ℝ}

def adjust (a b : ℝ) (F : ℕ → Code → Controls → ℝ × ℝ) (z : Code) (r : Controls) : Controls :=
  fun i => ((r i).1 - (F i z r).1 / a, (r i).2 - (F i z r).2 / b)

lemma corrected (ha : a ≠ 0) (h : SquareBound Q ε) (he : ε ≤ |a|/2) (hb : |b| ≤ |a|/2)
    (hx : Box x₀) (hy : Box x₁) :
    |(Q x₀ + b)/a| ≤ 1 ∧ |(Q x₀ + b)/a - (Q x₁ + b)/a| ≤ gap x₀ x₁ / 2 := by
  constructor
  · rw [abs_div,div_le_iff₀ (abs_pos.mpr ha),one_mul]
    exact (abs_add_le ..).trans ((add_le_add ((h _ hx).1.trans he) hb).trans_eq
      (add_halves _))
  rw [← sub_div,add_sub_add_right_eq_sub,abs_div,div_le_iff₀ (abs_pos.mpr ha)]
  exact (estimate h hx hy).trans ((mul_le_mul_of_nonneg_right he (gap_nonneg hx hy)).trans_eq
    (by ring))

lemma contracts_adjust (ha : a ≠ 0) (hb : b ≠ 0) (he : ε ≤ |a|/2) (he' : ε ≤ |b|/2)
    (hm : ∀ i, |m i z| ≤ |b|/2)
    (hf : ∀ i, SquareBound (fun r => (F i z r).1 - a*(r i).1) ε ∧
      SquareBound (fun r => (F i z r).2 - b*(r i).2 - m i z) ε) :
    Contracts (adjust a b F z) := by
  have hk (x y : Controls) (hx : Box x) (hy : Box y) (i : ℕ) :
      ‖adjust a b F z x i‖ ≤ 1 ∧ ‖adjust a b F z x i - adjust a b F z y i‖ ≤ gap x y / 2 := by
    have h₁ := corrected ha (hf i).1 he
      (show |(0:ℝ)| ≤ |a|/2 by rw [abs_zero]; positivity) hx hy
    have h₂ := corrected hb (hf i).2 he' (hm i) hx hy
    have eh (x : Controls) : adjust a b F z x i =
        (-(((F i z x).1-a*(x i).1)/a),-(((F i z x).2-b*(x i).2)/b)) := by
      dsimp [adjust]
      congr 1 <;> field_simp <;> ring
    simp only [add_zero,sub_add_cancel] at h₁ h₂
    rw [eh x,eh y]
    simp only [Prod.norm_def,Real.norm_eq_abs,Prod.fst_sub,Prod.snd_sub,neg_sub_neg,abs_neg,
      max_le_iff]
    exact ⟨⟨h₁.1,h₂.1⟩,(abs_sub_comm ..).le.trans h₁.2,(abs_sub_comm ..).le.trans h₂.2⟩
  exact ⟨fun x hx => box_iff.mpr fun i => (hk x x hx hx i).1,fun x y hx hy i =>
    (hk x y hx hy i).2⟩

lemma correct_iff (ha : a ≠ 0) (hb : b ≠ 0) :
    adjust a b F z x₀ = x₀ ↔ ∀ i, F i z x₀ = 0 := by
  simp [funext_iff,adjust,Prod.ext_iff,ha,hb,div_eq_zero_iff]


theorem simultaneous (ha : a ≠ 0) (hb : b ≠ 0) (he : ε ≤ |a|/2) (he' : ε ≤ |b|/2)
    (hm : ∀ z i, |m i z| ≤ |b|/2)
    (hc : ∀ i, ContinuousOn (Function.uncurry (F i)) (univ ×ˢ cubeSet))
    (hf : ∀ z i, SquareBound (fun r => (F i z r).1 - a*(r i).1) ε ∧
      SquareBound (fun r => (F i z r).2 - b*(r i).2 - m i z) ε) :
    ∃ R : Code → Controls, Continuous R ∧ ∀ z, Box (R z) ∧
      (∀ i, F i z (R z) = 0) ∧ ∀ s, Box s → (∀ i, F i z s = 0) → s = R z := by
  have ht : ContinuousOn (Function.uncurry (adjust a b F)) (univ ×ˢ cubeSet) := by
    apply continuousOn_pi.mpr
    intro i
    have hv := ((continuous_apply i).comp (continuous_snd (X := Code) (Y := Controls)))
    exact (hv.fst.continuousOn.sub ((hc i).fst.div_const _)).prodMk
      (hv.snd.continuousOn.sub ((hc i).snd.div_const _))
  obtain ⟨R,hR,hr⟩ := solve ht (fun z => contracts_adjust ha hb he he' (hm z) (hf z))
  exact ⟨R,hR,fun z => ⟨(hr z).1,(correct_iff ha hb).mp (hr z).2.1,
    fun s hs he => (hr z).2.2 s hs ((correct_iff ha hb).mpr he)⟩⟩

end Corner.Pulse
