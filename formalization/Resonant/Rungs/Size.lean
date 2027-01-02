module
public import Resonant.Rungs.Compare

@[expose] public noncomputable section
namespace Corner.Rungs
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


def weight (M : Cylinder) (h : ℝ) (u : graph S.A) :=
  energy (central S M h) u + S.d * Rayleigh.mass u

lemma weight_eq (M : Cylinder) (h : ℝ) (u : graph S.A) :
    weight M h u = ‖J S.A u‖^2 + ‖Meridian.Z S.A u‖^2 +
      (h*M.ρ)^2 * ‖X S.A u‖^2 + ‖Meridian.B S.A u‖^2 := by
  have he := (Complex.ofReal_pow ‖u‖ 2).trans
    ((inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u).symm.trans (graph_inner u u))
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    ← Complex.ofReal_add,Complex.ofReal_inj] at he
  rw [weight,central_eq,he]
  ring

lemma weight_nn (M : Cylinder) (h : ℝ) (u : graph S.A) : 0 ≤ weight M h u := by
  rw [weight_eq]
  positivity

lemma weight_sum (M : Cylinder) (h : ℝ) (u : graph S.A) :
    HasSum (fun q => (symbol S M h q + S.d) * amount S u q) (weight M h u) := by
  simpa only [add_mul,weight] using (series S M h u).add ((mass_sum S u).mul_left S.d)

lemma coeff_pos (M : Cylinder) (h : ℝ) (S : Scale) (q : Meridian.Index) :
    1 ≤ symbol S M h q + S.d := by
  have he := level_ge S (q.1,0)
  simp only [level,Int.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at he
  unfold symbol
  linarith only [he,sq_nonneg (h*M.ρ*q.2)]

def constant (M : Cylinder) := (min 1 M.ρ)⁻¹

lemma constant_pos (hm : ModelSmooth M) : 0 < constant M := inv_pos.mpr (lt_min one_pos hm.1)

lemma slot_size (hm : ModelSmooth M) (h : ℝ) (u : graph S.A) (i : Axis) :
    FlatForm.wt h i * ‖slot S i u‖ ≤ constant M * Real.sqrt (weight M h u) := by
  rw [constant,le_inv_mul_iff₀ (lt_min one_pos hm.1)]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (weight_nn ..),weight_eq,mul_pow]
  have h₁ := pow_le_pow_left₀ (le_min zero_le_one hm.1.le) (min_le_left 1 M.ρ) 2
  have h₂ := pow_le_pow_left₀ (le_min zero_le_one hm.1.le) (min_le_right 1 M.ρ) 2
  fin_cases i
  · change _ * (1*‖J S.A u‖)^2 ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖J S.A u‖),
      sq_nonneg ‖Meridian.Z S.A u‖,sq_nonneg (h*M.ρ*‖X S.A u‖),sq_nonneg ‖Meridian.B S.A u‖]
  · change _ * (1*‖Meridian.Z S.A u‖)^2 ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖Meridian.Z S.A u‖),
      sq_nonneg ‖J S.A u‖,sq_nonneg (h*M.ρ*‖X S.A u‖),sq_nonneg ‖Meridian.B S.A u‖]
  change _ * (h*‖X S.A u‖)^2 ≤ _
  nlinarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (h*‖X S.A u‖)),
    sq_nonneg ‖Meridian.Z S.A u‖,sq_nonneg ‖J S.A u‖,sq_nonneg ‖Meridian.B S.A u‖]


end Corner.Rungs
