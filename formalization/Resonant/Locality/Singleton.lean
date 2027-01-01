module
public import Resonant.Locality.Selection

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


variable {L : ℝ}

lemma vec_square (A : Resolution B h u) (hm : Mode B.d h u (A.val i) φ)
    (hc : Count B.d h u {A.val i} 1) (z : X B) :
    (A.coeff i z)^2 = (pair B (sample B φ) z)^2 := by
  have ha := sample_acts B A.pos A.reg hm
  rw [← base_sample A] at ha
  have hs := Isolate.simple_of_count A hc ha (sample_unit B hm)
  have he := (Crossing.fixed_acts A.pos ..).mpr (A.acts i)
  rcases hs.sign he (by rw [A.ortho,ite_eq_left rfl]) with h|h
  · rw [Resolution.coeff,h]
  rw [Resolution.coeff,h,map_neg,neg_apply,neg_sq]

lemma Selected.projection (sel : Selected B.d h (G h) a L i b)
    (q : Quasi B h G c u s) (hm : Mode B.d h (G h) b φ)
    (hh : 0 < h) (hr : h^L/4 ≤ 1) (ht : t ≤ 1)
    (hc : |c-b| ≤ h^L/4) (he : s ≤ h^L/4*t) :
    1-2*t ≤ (pair B (sample B φ) (sample B u))^2 := by
  obtain ⟨A⟩ := resolution B hh q.regular
  have ho := sel.ord
  obtain ⟨k,rfl,rfl⟩ := order_succ A ho
  have hi : ∀ j ∉ ({k} : Finset ℕ), h^L/4 ≤ |A.val j-c| := by
    intro j hj
    have hg := sel.gap _ _ (order A j)
      (fun h => hj (Finset.mem_singleton.mpr (Nat.succ.inj h)))
    linarith only [hg,hc,abs_sub_le (A.val j) c (A.val k)]
  have hl := q.project A (by positivity) hr ht he hi
  rw [Finset.sum_singleton,vec_square A hm sel.simple] at hl
  exact hl

structure Aligned (R : Regime ι) (v : Normal) (B B' : Base N) (D : Set (E N)) (U V F G : Family N)
    (S : Set ℝ) (a L : ℝ) (I : ι → ℕ) (α β : ι → ℝ) (Y W : ι → Field N) : Prop where
  bridge : Bridge v B B' D U V F G S a
  along : Along R S
  small : a ≤ 1/2
  order : 0 < L
  event : ∀ᶠ m in R.l,
    Both B.d B'.d (R.h m) (F (R.h m)) (G (R.h m)) a L (I m) (α m) (β m) ∧
    Mode B.d (R.h m) (F (R.h m)) (α m) (Y m) ∧ Mode B'.d (R.h m) (G (R.h m)) (β m) (W m)

end Corner.Locality
