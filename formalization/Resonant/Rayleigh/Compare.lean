module
public import Resonant.Rayleigh.MinMax

@[expose] public noncomputable section
namespace Corner.Rayleigh
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}


lemma diff_energy (T B : Op S) (u : graph S.A) :
    energy T u - energy B u ≤ ‖T-B‖ * ‖u‖^2 := by
  have hh : energy T u - energy B u = (⟪u,(T-B) u⟫_ℂ).re := by
    rw [sub_apply,inner_sub_right,Complex.sub_re]
    rfl
  rw [hh]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left ((T-B).le_opNorm u) (norm_nonneg u)).trans_eq (show ‖u‖ * (‖T-B‖ * ‖u‖) = ‖T-B‖ * ‖u‖^2 by ring)))

lemma nonneg (R : Resolution P) (n : ℕ) : 0 ≤ R.val n + P.shift := by
  have he := P.bound (R.vec n)
  rw [(P.eigen_iff _ _).mp (R.eig n),R.image,inner_self_eq_norm_sq_to_K,
    R.basis.orthonormal.1] at he
  simp only [one_pow,mul_one,Complex.ofReal_re,RCLike.ofReal_one] at he
  exact (mul_nonneg P.pos.le (sq_nonneg _)).trans he

def factor (R : Resolution P) (n : ℕ) := (R.val n + P.shift) / P.coef

lemma pos_factor (R : Resolution P) (n : ℕ) : 0 ≤ factor R n :=
  div_nonneg (nonneg R n) P.pos.le

lemma graph_estimate (R : Resolution P) (hu : energy P.T u ≤ R.val n * mass u) :
    ‖u‖^2 ≤ factor R n * mass u := by
  rw [factor,div_mul_eq_mul_div,le_div_iff₀ P.pos,add_mul,mul_comm]
  exact (P.bound u).trans (add_le_add hu le_rfl)

lemma relative (R : Resolution P) (D : Resolution Q) (n : ℕ) :
    D.val n - R.val n ≤ ‖Q.T-P.T‖ * factor R n := by
  obtain ⟨u,hne,h₁,h₂⟩ := cross R D n
  apply le_of_mul_le_mul_right _ (mass_pos hne)
  rw [sub_mul,mul_assoc]
  exact (sub_le_sub h₁ h₂).trans ((diff_energy _ _ u).trans
    (mul_le_mul_of_nonneg_left (graph_estimate R h₂) (norm_nonneg (Q.T-P.T))))

lemma near_bound (R : Resolution P) (D : Resolution Q) (hd : ‖Q.T-P.T‖ ≤ P.coef/2)
    (hu : energy Q.T u ≤ D.val n * mass u) : ‖u‖^2 ≤ 3 * factor R n * mass u := by
  have hc := P.pos
  have hh : D.val n - R.val n ≤ (R.val n + P.shift)/2 := by
    have he := (relative R D n).trans (mul_le_mul_of_nonneg_right hd (pos_factor R n))
    exact he.trans_eq (by rw [factor]; field_simp)
  have hl := mul_le_mul_of_nonneg_right hh (show 0 ≤ mass u from sq_nonneg _)
  have h₁ := diff_energy P.T Q.T u
  rw [norm_sub_rev P.T Q.T] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
  have h₃ : P.coef*‖u‖^2 ≤ energy P.T u + P.shift*mass u := P.bound u
  apply le_of_mul_le_mul_left _ hc
  rw [← mul_assoc,← mul_assoc P.coef,mul_comm P.coef (3:ℝ), mul_assoc (3:ℝ) P.coef,
    factor,mul_div_cancel₀ _ hc.ne']
  linarith only [hl,h₂,h₃,hu]

end Corner.Rayleigh
