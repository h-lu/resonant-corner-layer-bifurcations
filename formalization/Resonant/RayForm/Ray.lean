module
public import Resonant.NormalGap.Coercive
public import Resonant.Velocity.Pointwise

@[expose] public noncomputable section
namespace Corner.RayForm
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
open NormalGap
variable {W : Coeff N} {P Q : Line} {K H : ℝ}
/-- A radial function together with a bound on its squared integral. -/
structure Sized (d : Data N) (f : Line) (C : ℝ) : Prop where
  cont : ContinuousOn f (window d)
  bound : (∫ t in window d, f t ^ 2) ≤ C

namespace Sized

lemma pos (hf : Sized d f C) : 0 ≤ C :=
  (integral_nonneg fun _ => sq_nonneg _).trans hf.bound

lemma mono (hf : Sized d f C) (he : C ≤ K) : Sized d f K :=
  ⟨hf.cont,hf.bound.trans he⟩

lemma dom (hg : Sized d g C) (hf : ContinuousOn f (window d))
    (h : ∀ t ∈ window d, |f t| ≤ |g t|) : Sized d f C := by
  refine ⟨hf,(win_mono (hf.pow 2) (hg.cont.pow 2) ?_).trans hg.bound⟩
  intro t ht
  simpa only [sq_abs,Pi.pow_apply] using (pow_le_pow_left₀ (abs_nonneg _) (h t ht) 2)

lemma scale (hf : Sized d f C) (a : ℝ) : Sized d (fun t => a * f t) (a^2 * C) := by
  refine ⟨continuousOn_const.mul hf.cont,?_⟩
  simp only [mul_pow,integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.bound (sq_nonneg _)

lemma mul (hf : Sized d f C) (hg : ContinuousOn g (window d))
    (hb : ∀ t ∈ window d, |g t| ≤ K) : Sized d (fun t => g t * f t) (K^2 * C) := by
  apply (hf.scale K).dom (hg.mul hf.cont)
  intro t ht
  rw [Pi.mul_apply,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right ((hb _ ht).trans (le_abs_self _)) (abs_nonneg _)

lemma add (hf : Sized d f C) (hg : Sized d g K) :
    Sized d (fun t => f t + g t) (2*(C+K)) := by
  have h₁ : IntegrableOn (fun t => f t ^ 2) (window d) := win_int (hf.cont.pow 2)
  have h₂ : IntegrableOn (fun t => g t ^ 2) (window d) := win_int (hg.cont.pow 2)
  refine ⟨hf.cont.add hg.cont,?_⟩
  have he : (∫ t in window d, (f t + g t)^2) ≤
      ∫ t in window d, 2 * (f t ^ 2 + g t ^ 2) := by
    apply win_mono (((hf.cont.add hg.cont).pow 2))
      (continuousOn_const.mul ((hf.cont.pow 2).add (hg.cont.pow 2)))
    intro t _
    simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply]
    linarith only [sq_nonneg (f t-g t)]
  rw [integral_const_mul,integral_add h₁ h₂] at he
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add hf.bound hg.bound) (by norm_num))

lemma neg (hf : Sized d f C) : Sized d (fun t => -f t) C :=
  hf.dom hf.cont.neg fun _ _ => (abs_neg _).le

lemma sub (hf : Sized d f C) (hg : Sized d g K) :
    Sized d (fun t => f t - g t) (2*(C+K)) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma of_global (hf : Continuous f) (hi : MemLp f 2 volume)
    (h : (∫ t, f t ^ 2) ≤ C) : Sized d f C :=
  ⟨hf.continuousOn,(setIntegral_le_integral hi.integrable_sq (Eventually.of_forall
    (fun _ => sq_nonneg _))).trans h⟩

end Sized


end Corner.RayForm
