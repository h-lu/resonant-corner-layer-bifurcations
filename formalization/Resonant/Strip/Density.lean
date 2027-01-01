module
public import Resonant.Strip.Form

@[expose] public noncomputable section
namespace Corner.Strip
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale}
variable {F G : Field}
variable {u₀ u₁ : Triple} {i₀ j₀ : Axis} {r : Row} {P Q : Matrix}


def size (S : Scale) (p : Plane) (u : Triple) :=
  ‖u 0‖^2 + ‖u 1‖^2 + ‖u 2‖^2 + (S.A p.1)^2 * ‖u 0‖^2

lemma size_pos (S : Scale) (p : Plane) (hu : u₀ ≠ 0) : 0 < size S p u₀ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  have h₀ := sq_pos_of_pos (norm_pos_iff.mpr (show u₀ i ≠ 0 from hi))
  unfold size
  fin_cases i <;> dsimp at h₀ <;> positivity

lemma sesq_diag (z : ℂ) : sesq z z = ((‖z‖^2:ℝ):ℂ) := by
  rw [Complex.ofReal_pow]
  exact (RCLike.inner_apply' z z).symm.trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) z)

lemma flat_diag (S : Scale) (M : Cylinder) (h : ℝ) (p : Plane) (u : Triple) :
    (polar (flat S M h p) u u).re =
      ‖u 1‖^2 + (h*M.ρ)^2 * ‖u 2‖^2 + linear S p * ‖u 0‖^2 := by
  rw [polar_flat]
  simp only [sesq_diag,← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_re]

def localEnergy (M : Cylinder) (h : ℝ) (p : Plane) (u : Triple) :=
  fZ M h p * ‖u 1 - (rateZ M h p:ℂ)*u 0‖^2 +
  fX M h p * ‖u 2 - (drift M p:ℂ)*u 1 - (rateX M h p:ℂ)*u 0‖^2 +
  fV M h p * ‖u 0‖^2

lemma curved_diag (M : Cylinder) (h : ℝ) (p : Plane) (u : Triple) :
    (polar (curved M h p) u u).re = localEnergy M h p u := by
  rw [polar_curved]
  simp only [localEnergy,pair_z,pair_x,sesq_diag,← Complex.ofReal_mul,
    ← Complex.ofReal_add,Complex.ofReal_re]

lemma flat_bound (S : Scale) (M : Cylinder) (h : ℝ) (ha : S.d ≤ a) (hc : c ≤ 1)
    (hd : c ≤ (h*M.ρ)^2) (p : Plane) (u : Triple) :
    c * size S p u ≤ (polar (flat S M h p) u u).re + a*‖u 0‖^2 := by
  have he : linear S p + S.d = 1 + S.A p.1^2 := (S.shift.equation _).symm
  rw [flat_diag,size]
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖u 0‖),
    mul_le_mul_of_nonneg_right hc (sq_nonneg ‖u 1‖),
    mul_le_mul_of_nonneg_right hc (mul_nonneg (show 0 ≤ 1+S.A p.1^2 by positivity) (sq_nonneg ‖u 0‖)),
    mul_le_mul_of_nonneg_right hd (sq_nonneg ‖u 2‖),congrArg (· * ‖u 0‖^2) he]


end Corner.Strip
