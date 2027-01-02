module
public import Resonant.Locality.Projection

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


variable (A : Resolution B h u) (A' : Resolution B' h w)

def entry (f : Field N) (i j : ℕ) :=
  A'.coeff j (sample B' (f * A.fields i))

lemma entry_swap (hf : tsupport f ⊆ B.d.Ω) (hf' : tsupport f ⊆ B'.d.Ω)
    (hc : Continuous f) (i j : ℕ) : entry A A' f i j = entry A' A f j i := by
  have hi := moved_cont hf hc (classical_cont (A.mode i).1) B.ok.isOpen
  have hj := moved_cont hf' hc (classical_cont (A'.mode j).1) B'.ok.isOpen
  rw [entry,entry,Resolution.coeff,Resolution.coeff,Folds.pair_comm,
    pair_rep (read_sample B' hi.continuousOn) (A'.field_eq j),
    pair_rep (A.field_eq i) (read_sample B hj.continuousOn),cut_pair hf' hf]

lemma col_sum (hf : SliceCut B'.d D b c f) (hD : Label B'.d D)
    (h₁ : tsupport f ⊆ B.d.Ω) (I : Finset ℕ) (j : ℕ) :
    ∑ i ∈ I, (entry A A' f i j)^2 ≤ 1 := by
  simp_rw [entry_swap A A' h₁ (hf.support hD) hf.reg.continuous]
  exact (bessel A I _).trans (mass_le hf hD h₁ (A'.mode j))

lemma trace_sum (hf : SliceCut B'.d D b c f) (hD : Label B'.d D)
    (h₁ : tsupport f ⊆ B.d.Ω) (I J : Finset ℕ) (t : ℝ)
    (hg : ∀ i ∈ I, 1-2*t ≤ ∑ j ∈ J, (entry A A' f i j)^2) :
    I.card * (1 - 2*t) ≤ (J.card : ℝ) := by
  have h := Finset.sum_le_sum hg
  rw [Finset.sum_comm (s := I) (t := J)] at h
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using h.trans (Finset.sum_le_sum (fun j _ => col_sum A A' hf hD h₁ I j))

lemma compare (A : Resolution B h (F h)) (A' : Resolution B' h (G h))
    (hf : SliceCut B'.d D b c f) (hD : Label B'.d D)
    (h₁ : tsupport f ⊆ B.d.Ω) (hp : Transport B B' F G a f h s)
    (hr : 0 < r) (hr' : r ≤ 1) (ht : t ≤ 1) (hc : s ≤ r*t)
    (hi : A.val i ≤ a) (he : 2*((i:ℝ)+1)*t < 1) : A'.val i ≤ A.val i + r := by
  by_contra! hn
  have hh : ∀ l ∈ Finset.range (i+1), 1-2*t ≤ ∑ j ∈ Finset.range i, (entry A A' f l j)^2 := by
    intro l hl
    have hl' : A.val l ≤ A.val i := A.spec.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
    refine (hp _ (hl'.trans hi) _ (A.mode l)).project A' hr hr' ht hc ?_
    intro j hj
    have hj' : A'.val i ≤ A'.val j := A'.spec.mono (le_of_not_gt (mt Finset.mem_range.mpr hj))
    exact (show r ≤ A'.val j - A.val l by linarith only [hl',hn,hj']).trans (le_abs_self _)
  have hu := trace_sum A A' hf hD h₁ _ _ _ hh
  rw [Finset.card_range,Finset.card_range,Nat.cast_succ] at hu
  linarith

end Corner.Locality
