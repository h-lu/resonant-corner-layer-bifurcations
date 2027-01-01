module
public import Resonant.SeedSeries.Diagonal

@[expose] public noncomputable section
namespace Corner.SeedEstimate
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z : E N → Line} {F G T : Family N} {L : ℕ → Line} {W : Coeff N}
open Shell ShellInvariant
open SeedSeries Velocity
variable {D : Built v (0 : Field N) R} {B : Built v (seed N k I χ) U}
  {H : Built v p U}

def fast (h : ℝ) (x : E N) := rho x/h

def Rate (K : Set (E N)) (n : ℕ) (F : Family N) :=
  ∃ P, Major P ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, |F h x| ≤ h^n * P (fast h x)

lemma Rate.zero (K : Set (E N)) (n : ℕ) : Rate K n 0 :=
  ⟨_,Major.const le_rfl,Eventually.of_forall fun _ _ _ => by simp⟩

lemma Rate.congr (hf : Rate K n F)
    (he : ∀ᶠ h in 𝓝[>] (0:ℝ), EqOn (G h) (F h) K) : Rate K n G := by
  obtain ⟨P,hP,hp⟩ := hf
  refine ⟨P,hP,?_⟩
  filter_upwards [hp,he] with h hh he x hx
  rw [he hx]
  exact hh _ hx

lemma Rate.weaken (hf : Rate K n F) (hm : m ≤ n) : Rate K m F := by
  obtain ⟨P,hP,hp⟩ := hf
  refine ⟨P,hP,?_⟩
  filter_upwards [hp,RefBuild.small] with h hh he x hx
  exact (hh _ hx).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one he.1.le he.2.le hm) (hP.pos _))

lemma Rate.add (hf : Rate K n F) (hg : Rate K n G) : Rate K n (F+G) := by
  obtain ⟨P,hP,hp⟩ := hf
  obtain ⟨Q,hQ,hq⟩ := hg
  refine ⟨_,hP.add hQ,?_⟩
  filter_upwards [hp,hq] with h hp hq x hx
  rw [Pi.add_apply,Pi.add_apply,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (hp _ hx) (hq _ hx))

lemma Rate.sub (hf : Rate K n F) (hg : Rate K n G) : Rate K n (F-G) := by
  obtain ⟨P,hP,hp⟩ := hf
  obtain ⟨Q,hQ,hq⟩ := hg
  refine ⟨_,hP.add hQ,?_⟩
  filter_upwards [hp,hq] with h hp hq x hx
  rw [Pi.sub_apply,Pi.sub_apply,mul_add]
  exact (abs_sub _ _).trans (add_le_add (hp _ hx) (hq _ hx))

lemma Rate.const_mul (hf : Rate K n F) (c : ℝ) : Rate K n (c • F) := by
  obtain ⟨P,hP,hp⟩ := hf
  refine ⟨_,(Major.const (abs_nonneg c)).mul hP,?_⟩
  filter_upwards [hp] with h hp x hx
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,abs_mul,mul_left_comm (h^n)]
  exact mul_le_mul_of_nonneg_left (hp _ hx) (abs_nonneg _)

lemma Rate.sum {α : Type} {A : α → Family N} {t : Finset α}
    (hf : ∀ i ∈ t, Rate K n (A i)) : Rate K n (∑ i ∈ t, A i) := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero ..
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih (fun j hj => hf _ (Finset.mem_insert_of_mem hj)))

lemma Rate.trans (hf : Rate K n (F-G)) (hg : Rate K n (G-T)) : Rate K n (F-T) := by
  simpa only [sub_add_sub_cancel] using hf.add hg

end Corner.SeedEstimate
