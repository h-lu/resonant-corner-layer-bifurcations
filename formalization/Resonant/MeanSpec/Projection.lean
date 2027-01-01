module
public import Resonant.MeanSpec.Quasi

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}
lemma col_sum (A : Resolution B h u) (A' : Resolution B h w) (I : Finset ℕ) (j : ℕ) :
    ∑ l ∈ I, (A'.coeff j (sample B (A.fields l)))^2 ≤ 1 := by
  have he (l : ℕ) : A'.coeff j (sample B (A.fields l)) = A.coeff l (A'.vec j) := by
    rw [sample_of (classical_cont (A.mode l).1) (A.field_eq l),Resolution.coeff,Resolution.coeff]
    exact Folds.pair_comm ..
  simp_rw [he]
  exact (bessel A I _).trans (by rw [← pair_self,A'.ortho,ite_eq_left rfl])

lemma compare (A : Resolution B h u) (A' : Resolution B h (V h))
    (hp : ∀ b ≤ a, ∀ φ, Mode B.d h u b φ → Quasi B h V b φ s)
    (hr : 0 < r) (hr' : r ≤ 1) (ht : t ≤ 1) (hc : s ≤ r*t)
    (hi : A.val i ≤ a) (he : 2*((i:ℝ)+1)*t < 1) : A'.val i ≤ A.val i + r := by
  by_contra! hn
  have hh : ∀ l ∈ Finset.range (i+1), 1-2*t ≤ ∑ j ∈ Finset.range i, (A'.coeff j (sample B (A.fields l)))^2 := by
    intro l hl
    have hl' : A.val l ≤ A.val i := A.spec.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
    refine (hp _ (hl'.trans hi) _ (A.mode l)).project A' hr hr' ht hc ?_
    intro j hj
    have hj' : A'.val i ≤ A'.val j := A'.spec.mono (le_of_not_gt (mt Finset.mem_range.mpr hj))
    exact (show r ≤ A'.val j - A.val l by linarith only [hl',hn,hj']).trans (le_abs_self _)
  have h₀ := Finset.sum_le_sum hh
  rw [Finset.sum_comm (s := Finset.range (i+1)) (t := Finset.range i)] at h₀
  have hu : (Finset.range (i+1)).card * (1 - 2*t) ≤ ((Finset.range i).card : ℝ) := by
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using h₀.trans
      (Finset.sum_le_sum (fun j _ => col_sum A A' (Finset.range (i+1)) j))
  rw [Finset.card_range,Finset.card_range,Nat.cast_succ] at hu
  linarith



end Corner.MeanSpec
