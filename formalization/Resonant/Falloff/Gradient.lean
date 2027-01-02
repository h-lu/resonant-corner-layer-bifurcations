module
public import Resonant.Falloff.Weight

@[expose] public noncomputable section
namespace Corner.Falloff
open Set Filter Topology Metric MeasureTheory TopologicalSpace NormalODE
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g u a : Line} {v : Normal} {M : Cylinder}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {l q : ℤ}

open Envelope
variable {A B R D σ τ : ℝ}


lemma first_bound (hf : Pulse F) :
    ∃ A > 0, ∀ p, ‖fderiv ℝ (swap F) p‖ ≤ A := by
  obtain ⟨A,hA,ha⟩ := hf.estimate 1 0
  exact ⟨A,hA,fun p => by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_one] using ha p.1 p.2⟩

lemma second_bound (hf : Pulse F) :
    ∃ B > 0, ∀ p, ‖JetPull.second (swap F) p‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := hf.estimate 2 0
  refine ⟨B,hB,fun p => ?_⟩
  rw [JetPull.second,← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
  simpa only [pow_zero,one_mul] using hb p.1 p.2

lemma ball (hf : Fast F) (hb : 0 < b) :
    ∃ D > 0, ∀ p : Plane, ∀ q ∈ closedBall p 1,
      ‖swap F q‖ ≤ (D * Real.exp (-(b*|p.1|)))^2 := by
  obtain ⟨C,hC,h⟩ := hf (2*b) (by positivity)
  refine ⟨Real.sqrt (C * Real.exp (2*b)),by positivity,fun p q hq => ?_⟩
  have he : |p.1| - |q.1| ≤ 1 := by
    have hd : dist q.1 p.1 ≤ 1 := (le_max_left _ _).trans (mem_closedBall.mp hq)
    rw [dist_comm,Real.dist_eq] at hd
    exact (abs_sub_abs_le_abs_sub _ _).trans hd
  rw [mul_pow,Real.sq_sqrt (by positivity),← Real.exp_nat_mul,mul_assoc,← Real.exp_add]
  exact (h q.2 q.1).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by push_cast; nlinarith [mul_le_mul_of_nonneg_left he hb.le])) hC.le)


end Corner.Falloff
