module
public import Resonant.Passage.Track

@[expose] public noncomputable section
namespace Corner.Passage
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}


variable {U : Param → ℕ → ℝ} {b₀ : ℕ → ℝ}

lemma Track.steps (H : Track U b₀ e B₀ g₀ p₀ K r) (hd : 0 < d)
    (ht : p₀/d * (K+|e|) + 2*r < g₀) (j : ℕ) (t : Param) (hj : (t:ℝ) = j*(p₀/d)) :
    OnTarget U b₀ e B₀ d r t := by
  induction j generalizing t with
  | zero =>
    have he : t = 0 := Subtype.ext (by simpa using hj)
    rw [he]
    exact H.init d
  | succ j ih =>
    have hp := div_pos H.width hd
    rw [Nat.cast_succ,add_mul,one_mul] at hj
    have he : p₀/d ≤ (t:ℝ) := by
      rw [hj]
      exact le_add_of_nonneg_left (by positivity)
    let s : Param := ⟨(t:ℝ) - p₀/d,sub_nonneg.mpr he,
      (sub_le_self _ hp.le).trans t.2.2⟩
    have hs : (s:ℝ) = j*(p₀/d) := by
      dsimp [s]
      rw [hj,add_sub_cancel_right]
    have hu : (t:ℝ) - s = p₀/d := sub_sub_cancel _ _
    apply H.step (s := s) hd _ _ (ih s hs)
    · rw [hu,mul_div_cancel₀ _ hd.ne']
    · rwa [hu,abs_of_pos hp]

theorem Track.finish (H : Track U b₀ e B₀ g₀ p₀ K r) (hd : 0 < d) (hk : 0 ≤ K)
    (ht : p₀/d * (K+|e|) + 2*r < g₀) (hn : |b₀ n| + (d+p₀) ≤ B₀) (σ : Bool) :
    |U 1 (ix n σ) - (b₀ n + e)| ≤ r := by
  let j := ⌈d/p₀⌉₊
  have hp := H.width
  have hl : d ≤ (j:ℝ)*p₀ := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hu : (j:ℝ)*p₀ < d+p₀ := by
    have h : (j:ℝ) < d/p₀ + 1 := Nat.ceil_lt_add_one (by positivity)
    have he := mul_lt_mul_of_pos_right h hp
    rwa [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at he
  have hj := hd.trans_le hl
  have h₁ := div_le_div_of_nonneg_left hp.le hd hl
  have h₂ := lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_right h₁ (add_nonneg hk (abs_nonneg _))) le_rfl) ht
  have h₃ : (↑(1:Param):ℝ) = j * (p₀/((j:ℝ)*p₀)) := by
    rw [Set.Icc.coe_one,← mul_div_assoc,div_self hj.ne']
  have he := H.steps hj h₂ j 1 h₃ n (by
    rw [Set.Icc.coe_one,mul_one]
    exact (add_le_add le_rfl hu.le).trans hn) σ
  simpa only [aim,Set.Icc.coe_one,one_mul] using he

end Corner.Passage
