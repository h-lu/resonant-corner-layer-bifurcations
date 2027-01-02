module
public import Resonant.DiagonalPair.Mixed

@[expose] public noncomputable section
namespace Corner.DiagonalPair
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open PairAxes PhaseIndex
variable {D : Axes k m n} {x₁ : E m} {x₂ : E n}

lemma dimension (D : Axes k m n) : k = m+n := by
  have he := D.split.toLinearEquiv.finrank_eq
  rwa [Module.finrank_prod,Reduce.Negative.dim,Reduce.Negative.dim,Reduce.Negative.dim] at he

theorem robust (D : Axes k m n) (ha : 0 < a) (hb : 2*a ≤ |b|) (hc : 2*a ≤ |c|) :
    PhaseFiber.Robust (block D b c) a
      ((if b < 0 then m else 0) + (if c < 0 then n else 0)) := by
  intro J hs h
  have hn := trivial_kernel hb hc ha h
  by_cases h₁ : b < 0
  · rw [ite_eq_left h₁]
    rw [abs_of_neg h₁] at hb
    by_cases h₂ : c < 0
    · rw [ite_eq_left h₂,← dimension D]
      rw [abs_of_neg h₂] at hc
      exact PhaseIndex.negative hs fun _ hx => neg h (by linarith) (by linarith) ha hx
    rw [ite_eq_right h₂,add_zero]
    rw [abs_of_nonneg (le_of_not_gt h₂)] at hc
    exact ⟨hs,Reduce.Negative.dim _,first_negative hs h (by linarith) hc ha,hn⟩
  rw [ite_eq_right h₁,zero_add]
  rw [abs_of_nonneg (le_of_not_gt h₁)] at hb
  by_cases h₂ : c < 0
  · rw [ite_eq_left h₂]
    rw [abs_of_neg h₂] at hc
    exact ⟨hs,Reduce.Negative.dim _,second_negative hs h (by linarith) hb ha,hn⟩
  rw [ite_eq_right h₂]
  rw [abs_of_nonneg (le_of_not_gt h₂)] at hc
  exact PhaseIndex.positive hs fun _ hx => pos h hb hc ha hx

end Corner.DiagonalPair
