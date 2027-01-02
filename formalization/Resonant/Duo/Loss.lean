module
public import Resonant.Duo.Signed

@[expose] public noncomputable section
namespace Corner.Duo
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}
open Passage
variable {α β α' β' : ℂ} {I : Finset ℕ} {c₀ : ℕ → ℂ}


def Residual (M : Cylinder) (h : ℝ) (T : Op S) (a ε : ℝ) (u : graph S.A) :=
  ∀ z, ‖⟪z,defect T a u⟫_ℂ‖ ≤ ε * Real.sqrt (Rungs.weight M h z)

def Controls (P : Problem S) (M : Cylinder) (h : ℝ) :=
  ∀ z, Rungs.weight M h z / 2 ≤ energy P.T z + S.d * Rayleigh.mass z

lemma controls (F : Arc S M h δ) (t : Param) : Controls (F.problem t.2 0) M h :=
  fun z => F.controls t.2 z 0

lemma Outside.lower (H : Outside R a r u w) (I : Finset ℕ) :
    r * sumSq R w I ≤ distSum R a w I := by
  rw [sumSq,Finset.mul_sum,distSum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : |R.val i - a| < r
  · simp [H.vanish _ hi]
  exact mul_le_mul_of_nonneg_right (le_of_not_gt hi) (sq_nonneg _)

lemma scalar {y : ℝ} (hr : 0 < r) (hu : r ≤ 1) (hk : 0 ≤ K)
    (hm : 0 ≤ x) (hl : r*x ≤ y)
    (he : y^2 ≤ ε^2 * (2 * (y + K*x))) :
    r^2 * x ≤ 2 * ε^2 * (1+K) := by
  have hy := (mul_nonneg hr.le hm).trans hl
  have hp : 0 ≤ 2*ε^2*(1+K) := by positivity
  by_cases hx : x = 0
  · simpa [hx] using hp
  have hh := (mul_pos hr (lt_of_le_of_ne hm (Ne.symm hx))).trans_le hl
  have hc : r*(y + K*x) ≤ (1+K)*y := by
    linarith only [mul_le_mul_of_nonneg_left hl hk,mul_le_mul_of_nonneg_right hu hy]
  have h₀ : r*y ≤ 2*ε^2*(1+K) := by
    apply le_of_mul_le_mul_right _ hh
    linarith only [mul_le_mul_of_nonneg_left he hr.le,
      mul_le_mul_of_nonneg_left hc (sq_nonneg ε)]
  exact (by rw [sq,mul_assoc]; exact (mul_le_mul_of_nonneg_left hl hr.le).trans h₀)

lemma Outside.partial_bound (H : Outside R a r u w) (I : Finset ℕ)
    (hc : Controls P M h) (he : Residual M h P.T a ε u)
    (hr : 0 < r) (hu : r ≤ 1) (hk : 0 ≤ K) (ha : a + S.d ≤ K) :
    r^2 * sumSq R w I ≤ 2 * ε^2 * (1+K) := by
  let z := testSum R a w I
  have hx : 0 ≤ sumSq R w I := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply scalar hr hu hk hx (H.lower I)
  have hy : 0 ≤ distSum R a w I := (mul_nonneg hr.le hx).trans (H.lower I)
  have h₁ : distSum R a w I ≤ ε * Real.sqrt (Rungs.weight M h z) := by
    rw [← H.pair]
    exact (Complex.re_le_norm _).trans (he z)
  have h₂ := pow_le_pow_left₀ hy h₁ 2
  rw [mul_pow,Real.sq_sqrt (weight_nn ..)] at h₂
  refine h₂.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have hb := (hc z).trans (test_energy R a w I)
  linarith only [hb,mul_le_mul_of_nonneg_right ha hx]

theorem Outside.mass (H : Outside R a r u w) (hc : Controls P M h)
    (he : Residual M h P.T a ε u) (hr : 0 < r) (hu : r ≤ 1) (hk : 0 ≤ K) (ha : a + S.d ≤ K) :
    r^2 * Rayleigh.mass w ≤ 2 * ε^2 * (1+K) := by
  have ht : Tendsto (fun n => sumSq R w (Finset.range n)) atTop (𝓝 (Rayleigh.mass w)) :=
    (sq_sum R.basis (J S.A w)).tendsto_sum_nat
  exact le_of_tendsto (ht.const_mul (r^2)) (Eventually.of_forall fun _ =>
    H.partial_bound _ hc he hr hu hk ha)


end Corner.Duo
