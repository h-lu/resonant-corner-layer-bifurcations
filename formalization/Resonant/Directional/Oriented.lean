module
public import Resonant.Directional.Level

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {N : ℕ} {B : Base N} {d : Data N} {U F : Family N} {χ : RealChart N}
  {φ ψ g : Field N} {u v w : X B} {i : ℕ} {h H a b δ r t x y μ L A₀ T p K β : ℝ}


lemma rising {f : Line} (hp : ∀ x : ℝ, |x| ≤ r → 0 < deriv f x) :
    StrictMonoOn f (Icc (-r) r) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc ..) ?_ fun x hx =>
    hp x (abs_le.mpr (interior_subset hx))
  intro x hx
  have hd : DifferentiableAt ℝ f x := by
    by_contra hn
    exact (hp _ (abs_le.mpr hx)).ne' (deriv_zero_of_not_differentiableAt hn)
  exact hd.continuousAt.continuousWithinAt

lemma oriented {F G f : Line} {m M c : ℝ}
    (h₁ : ∀ x, |x| ≤ r → 0 < deriv F x ∧ f x = m + F x^2)
    (h₂ : ∀ x, |x| ≤ r → 0 < deriv G x ∧ f x = M + G x^2)
    (h₃ : ∃ x : ℝ, |x| ≤ r ∧ f x = m) (hc : |c| ≤ r) (he : f c = M) :
    m = M ∧ ∀ x : ℝ, |x| ≤ r → F x = G x := by
  obtain ⟨y,hy,hy'⟩ := h₃
  have hm : m = M := le_antisymm
    (by rw [← he,(h₁ _ hc).2]; exact le_add_of_nonneg_right (sq_nonneg _))
    (by rw [← hy',(h₂ _ hy).2]; exact le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨hm,fun x hx => ?_⟩
  have hF : F c = 0 := sq_eq_zero_iff.mp
    (by linarith only [he,hm,(h₁ _ hc).2])
  have hG : G c = 0 := sq_eq_zero_iff.mp
    (by linarith only [he,(h₂ _ hc).2])
  have h₄ := rising (fun u hu => (h₁ u hu).1)
  have h₅ := rising (fun u hu => (h₂ u hu).1)
  have hx' : x ∈ Icc (-r) r := abs_le.mp hx
  have hc' : c ∈ Icc (-r) r := abs_le.mp hc
  have hh : F x ^ 2 = G x ^ 2 := by linarith only [hm,(h₁ _ hx).2,(h₂ _ hx).2]
  rcases lt_trichotomy x c with h|h|h
  · have hf := h₄ hx' hc' h
    have hg := h₅ hx' hc' h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hh).resolve_right (by linarith only [hf,hg,hF,hG])
  · rw [h,hF,hG]
  · have hf := h₄ hc' hx' h
    have hg := h₅ hc' hx' h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hh).resolve_right (by linarith only [hf,hg,hF,hG])

open Corner.Germ
lemma identify {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : A × ℝ → ℝ} {m : Morse f} {v : A} {s : ℝ}
    (hm : Minimum d U H t r χ) (ha : 0 < a) (hs : 0 < s)
    (hc : |m.center v a| ≤ r) (hd : ∀ x, |x| ≤ r → m.Direct (v,x/a))
    (he : ∀ x, |x| ≤ r → χ.M₃ d t * χ.G t x = s^2*f (v,x/a)) :
    χ.m t = m.bottom v s ∧ ∀ x, |x| ≤ r → χ.Y t x = m.out v a s x := by
  apply oriented (f := fun x => χ.M₃ d t * χ.G t x) _ _ _ hc
  · rw [he _ hc,Morse.center,mul_div_cancel_left₀ _ ha.ne']
    rfl
  · intro x hx
    have hg := hm.2.1 x hx
    exact ⟨hg.2.2.2.2.2.2.2.2.1,hg.2.2.2.2.2.2.2.2.2.1⟩
  · exact fun x hx => ⟨(hd x hx).derivative ha hs,(he _ hx).trans (hd x hx).square⟩
  · obtain ⟨x,hx,hv,_⟩ := hm.2.2.1
    exact ⟨x,hx.le,hv⟩
end Corner.Directional
