module
public import Resonant.SeedSeries.Seed

@[expose] public noncomputable section
namespace Corner.SeedSeries
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z F G : E N → Line} {W : Coeff N}
open Shell ShellInvariant
variable {S T P : Field N → Prop} {J : Retraction v}
open NormalODE
variable {ρ : Field N}
variable {D : Built v (0 : Field N) R} {B : Built v (seed N k I χ) U}
  {H : Built v p U}

/-- A degree-two change, plus a general term of at least twice the weighted order.
The index j already counts powers of h outside the coefficient. -/
def Split (O : Set (E N)) (k j : ℕ) (Y : E N → Line) :=
  ∃ Z, Tier O (k+1-j) (Quad O) Z ∧ Vanish O (2*k+2-j) (Y-Z)

lemma Split.zero (O : Set (E N)) (k j : ℕ) : Split O k j 0 :=
  ⟨0,.zero,by rw [sub_zero]; exact .zero⟩

lemma Split.linear (hz : Tier O (k+1-j) (Quad O) Z) : Split O k j Z :=
  ⟨Z,hz,by rw [sub_self]; exact .zero⟩

lemma Split.high (hz : Vanish O (2*k+2-j) Z) : Split O k j Z :=
  ⟨0,.zero,by rwa [sub_zero]⟩

lemma Split.congr (hy : Split O k j Y) (he : EqOn Z Y O) : Split O k j Z := by
  obtain ⟨F,hf,hr⟩ := hy
  exact ⟨F,hf,hr.congr (fun x hx => congrArg (· - F x) (he hx))⟩

lemma Split.add (hy : Split O k j Y) (hz : Split O k j Z) : Split O k j (Y+Z) := by
  obtain ⟨F,hf,hr⟩ := hy
  obtain ⟨G,hg,hs⟩ := hz
  exact ⟨F+G,hf.add hg,by rw [add_sub_add_comm]; exact hr.add hs⟩

lemma Split.sub (hy : Split O k j Y) (hz : Split O k j Z) : Split O k j (Y-Z) := by
  obtain ⟨F,hf,hr⟩ := hy
  obtain ⟨G,hg,hs⟩ := hz
  exact ⟨F-G,hf.sub hg,by rw [sub_sub_sub_comm]; exact hr.sub hs⟩

lemma Split.sum {α : Type} {f : α → E N → Line} {t : Finset α}
    (hf : ∀ i ∈ t, Split O k j (f i)) : Split O k j (∑ i ∈ t, f i) := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero ..
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih (fun i hi => hf _ (Finset.mem_insert_of_mem hi)))

lemma Split.total (hy : Split O k j Y) (ho : Patch O) (hN : 1 ≤ N) :
    Vanish O (k+1-j) Y := by
  obtain ⟨F,hf,hr⟩ := hy
  have ht := Tier.drop hr ho ho.free (by omega : k+1-j ≤ 2*k+2-j)
  simpa only [sub_add_cancel] using! ht.add (hf.erase (ho.quad hN))

lemma Split.solve (hy : Split O k j Y) (J : Retraction v) :
    Split O k j (SeedSeries.solve J Y) := by
  obtain ⟨F,hf,hr⟩ := hy
  exact ⟨_,hf.solve J,by rw [← solve_sub]; exact hr.solve J⟩

lemma Split.raise (hy : Split O k i Y) (ho : Patch O) (hN : 1 ≤ N) (hi : i ≤ j) :
    Split O k j Y := by
  obtain ⟨F,hf,hr⟩ := hy
  exact ⟨F,hf.drop ho (ho.quad hN) (by omega),Tier.drop hr ho ho.free (by omega)⟩

end Corner.SeedSeries
