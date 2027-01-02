module
public import Resonant.Rungs.Move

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


def ix (n : ℕ) (σ : Bool) := modeIndex n σ - 1

def Two (f : ℕ → ℝ) (a r : ℝ) :=
  ∃ i j : ℕ, i ≠ j ∧ |f i - a| ≤ r ∧ |f j - a| ≤ r

lemma ix_low (hn : n ≠ 0) : ix n false = 2*n-1 := by simp [ix,modeIndex,hn]

lemma ix_high (hn : n ≠ 0) : ix n true = 2*n := by simp [ix,modeIndex,hn]

lemma neighbor (hn : n ≠ 0) (hi : ix (n-1) true < i) (hj : i < ix (n+1) false) :
    i = ix n false ∨ i = ix n true := by
  rw [ix_low hn,ix_high hn]
  rw [ix_low (by omega)] at hj
  by_cases he : n-1 = 0
  · simp [ix,modeIndex,he] at hi
    omega
  rw [ix_high he] at hi
  omega

lemma inside (hf : Monotone f₀) (hn : n ≠ 0)
    (hl : f₀ (ix (n-1) true) < a-r) (hh : a+r < f₀ (ix (n+1) false))
    (hi : |f₀ i - a| ≤ r) :
    i = ix n false ∨ i = ix n true := by
  apply neighbor hn
  · exact lt_of_not_ge (fun he => by linarith only [hf he,hl,abs_le.mp hi])
  · exact lt_of_not_ge (fun he => by linarith only [hf he,hh,abs_le.mp hi])

lemma Two.read (ht : Two f₀ a r) (hf : Monotone f₀) (hn : n ≠ 0)
    (hl : f₀ (ix (n-1) true) < a-r) (hh : a+r < f₀ (ix (n+1) false)) (σ : Bool) :
    |f₀ (ix n σ) - a| ≤ r := by
  obtain ⟨i,j,hij,hi,hj⟩ := ht
  rcases inside hf hn hl hh hi with rfl|rfl <;> rcases inside hf hn hl hh hj with h|h
  · exact (hij h.symm).elim
  · rw [h] at hj
    cases σ <;> assumption
  · rw [h] at hj
    cases σ <;> assumption
  exact (hij h.symm).elim


end Corner.Passage
