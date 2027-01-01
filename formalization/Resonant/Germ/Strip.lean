module
public import Resonant.Germ.Rescale

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open scoped ContDiff
namespace Morse
variable {f : E × ℝ → ℝ} {p : E} {x y a s r : ℝ} {h : ℝ → ℝ} {m : Morse f}

structure Strip (m : Morse f) (p : E) (a s r : ℝ) (h : ℝ → ℝ) : Prop where
  horizontal : 0 < a
  vertical : 0 < s
  direct : ∀ x : ℝ, |x| ≤ r → m.Direct (p,x/a)
  equation : ∀ x : ℝ, |x| ≤ r → h x = s^2 * f (p,x/a)
  interior : |m.center p a| < r
  zero : m.X (p,0) = m.c p
  root : ∀ y : ℝ, y^2 = -m.bottom p s →
    |m.back p a s y| < r ∧ m.Y (p,m.X (p,y/s)) = y/s

namespace Strip
variable (hs : m.Strip p a s r h)
include hs

lemma convex : StrictConvexOn ℝ (Icc (-r) r) h := by
  have h₁ (q : ℝ) (hq : q ∈ Icc (-r/a) (r/a)) : m.Direct (p,q) := by
    have hh := hs.direct (q*a) (abs_le.mpr
      ⟨(div_le_iff₀ hs.horizontal).mp hq.1,(le_div_iff₀ hs.horizontal).mp hq.2⟩)
    rwa [mul_div_cancel_right₀ _ hs.horizontal.ne'] at hh
  apply rescale_strict (g := fun t => f (p,t)) hs.horizontal (pow_pos hs.vertical 2) _ hs.equation
  exact strictConvexOn_of_deriv2_pos' (convex_Icc _ _)
    (fun q hq => (x_smooth (h₁ q hq).smooth).continuousAt.continuousWithinAt)
    (fun q hq => (h₁ q hq).convex)

lemma square (hx : |x| ≤ r) : h x = m.bottom p s + m.out p a s x ^ 2 :=
  (hs.equation _ hx).trans (hs.direct _ hx).square

lemma recover (hx : |x| ≤ r) : m.back p a s (m.out p a s x) = x :=
  (hs.direct x hx).recover hs.horizontal hs.vertical

lemma unique_min :
    ∃ x₀ : ℝ, |x₀| < r ∧ h x₀ = m.bottom p s ∧
      ∀ x : ℝ, |x| ≤ r → x ≠ x₀ → m.bottom p s < h x := by
  refine ⟨m.center p a,hs.interior,?_,?_⟩
  · rw [hs.equation _ hs.interior.le,center,mul_div_cancel_left₀ _ hs.horizontal.ne']
    rfl
  intro x hx hn
  rw [hs.square hx]
  refine lt_add_of_pos_right _ (sq_pos_of_ne_zero ?_)
  intro he
  have hh := hs.recover hx
  rw [he,back,zero_div,hs.zero] at hh
  exact hn hh.symm

lemma back_root (hy : y^2 = -m.bottom p s) :
    |m.back p a s y| < r ∧ h (m.back p a s y) = 0 ∧ m.out p a s (m.back p a s y) = y := by
  obtain ⟨hr,he⟩ := hs.root y hy
  have hh : m.out p a s (m.back p a s y) = y := by
    rw [out,back,mul_div_cancel_left₀ _ hs.horizontal.ne',he,mul_div_cancel₀ _ hs.vertical.ne']
  exact ⟨hr,by rw [hs.square hr.le,hh,hy,add_neg_cancel],hh⟩

lemma roots {G : ℝ → ℝ} {M : ℝ} (hM : 0 < M) (he : ∀ x, h x = M * G x)
    (hy : y^2 = -m.bottom p s) :
    ∃! x, |x| ≤ r ∧ G x = 0 ∧ m.out p a s x = y := by
  obtain ⟨hr,hg,ho⟩ := hs.back_root hy
  rw [he] at hg
  refine ⟨m.back p a s y,⟨hr.le,(mul_eq_zero.mp hg).resolve_left hM.ne',ho⟩,?_⟩
  rintro x ⟨hx,_,rfl⟩
  exact (hs.recover hx).symm
end Strip
end Morse

end Corner.Germ
