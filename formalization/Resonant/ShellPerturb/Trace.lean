module
public import Resonant.ShellPerturb.Quasi

@[expose] public noncomputable section
namespace Corner.ShellPerturb
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}


lemma overlap (A : Resolution B h u) (he : B.d.Ω = d.Ω)
    (hm : Mode d h w b φ) (i : ℕ) :
    A.coeff i (sample B φ) = Pairing d (A.fields i) φ := by
  have hc := classical_cont ((classical_eq he).mpr hm.1)
  rw [Resolution.coeff,pair_rep (A.field_eq i) (read_sample B hc),pair_eq he]

lemma symmetric (d : Data N) (φ ψ : Field N) : Pairing d φ ψ = Pairing d ψ φ := by
  simp only [Pairing,mul_comm]

lemma column (A : Resolution B h u) (A' : Resolution B' h w)
    (he : B.d.Ω = B'.d.Ω) (I : Finset ℕ) (j : ℕ) :
    ∑ i ∈ I, (A'.coeff j (sample B' (A.fields i)))^2 ≤ 1 := by
  have hf (i) : A'.coeff j (sample B' (A.fields i)) = A.coeff i (sample B (A'.fields j)) := by
    rw [overlap A' he.symm (A.mode i),overlap A he (A'.mode j),pair_eq he,symmetric]
  simp_rw [hf]
  exact (bessel A I _).trans_eq (energy he (A'.mode j))

lemma compare (A : Resolution B h (F h)) (A' : Resolution B' h (G h))
    (he : B.d.Ω = B'.d.Ω)
    (hp : ∀ b φ, Mode B.d h (F h) b φ → b ≤ 1 → Quasi B' h G b φ s)
    (hr : 0 < r) (hr' : r ≤ 1) (ht : t ≤ 1) (hc : s ≤ r*t)
    (hi : A.val i ≤ 1) (hn : 2*((i:ℝ)+1)*t < 1) : A'.val i ≤ A.val i + r := by
  by_contra! ha
  have hh : ∀ l ∈ Finset.range (i+1),
      1-2*t ≤ ∑ j ∈ Finset.range i, (A'.coeff j (sample B' (A.fields l)))^2 := by
    intro l hl
    have hl' : A.val l ≤ A.val i := A.spec.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
    refine (hp _ _ (A.mode l) (hl'.trans hi)).project A' hr hr' ht hc ?_
    intro j hj
    have hj' : A'.val i ≤ A'.val j := A'.spec.mono (le_of_not_gt (mt Finset.mem_range.mpr hj))
    exact (show r ≤ A'.val j - A.val l by linarith only [hl',ha,hj']).trans (le_abs_self _)
  have h₁ := Finset.sum_le_sum hh
  rw [Finset.sum_comm (s := Finset.range (i+1)) (t := Finset.range i)] at h₁
  have h₂ := h₁.trans (Finset.sum_le_sum (fun j _ => column A A' he _ j))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_range,Nat.cast_succ] at h₂
  linarith


end Corner.ShellPerturb
