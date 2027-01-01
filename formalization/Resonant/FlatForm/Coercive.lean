module
public import Resonant.FlatForm.Perturb

@[expose] public noncomputable section
namespace Corner.FlatForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Strip Trial
variable {F G : Strip.Field} {I J₀ : Axis} {p₀ : Plane}


lemma diagonal {y : H} (hf : Rep y f) :
    ⟪y,y⟫_ℂ = (period:ℂ) * ((waveNorm f)^2:ℝ) := by
  rw [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,hf.norm_sq,Complex.ofReal_mul]

lemma energy (S : Scale) (M : Cylinder) (h : ℝ) (hf : rapidWave f) :
    (core S M h hf hf).re = waveNorm (dz f)^2 + (h*M.ρ)^2 * waveNorm (dx f)^2 +
      waveNorm (times S.A f)^2 + (1-S.d)*waveNorm f^2 := by
  have hr := lifted S hf
  have ht : core S M h hf hf =
      ((waveNorm (dz f)^2 + (h*M.ρ)^2 * waveNorm (dx f)^2 +
        waveNorm (times S.A f)^2 + (1-S.d)*waveNorm f^2 : ℝ):ℂ) := by
    rw [core,div_eq_iff period_ne]
    simp only [central,add_apply,smul_apply,inner_add_right,inner_scale_right,square_pair,
      diagonal hr.z,diagonal hr.x,diagonal hr.weight,diagonal hr.val,waveJet,
      Complex.ofReal_add,Complex.ofReal_mul]
    ring
  rw [ht,Complex.ofReal_re]

def coercivity (M : Cylinder) := min 1 (M.ρ^2) / 3

lemma coercivity_pos (hm : ModelSmooth M) : 0 < coercivity M :=
  div_pos (lt_min one_pos (sq_pos_of_pos hm.1)) (by norm_num)

lemma three (a b c : ℝ) : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]

lemma core_bound (S : Scale) (M : Cylinder) (h : ℝ) (hf : rapidWave f) :
    coercivity M * Trial.size h f ^ 2 ≤ (core S M h hf hf).re + S.d * waveNorm f ^ 2 := by
  rw [energy,Trial.size,coercivity]
  have hm : 0 ≤ min 1 (M.ρ^2) := le_min zero_le_one (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (three ..) (div_nonneg hm (by norm_num))).trans ?_
  have h₁ := min_le_left (1:ℝ) (M.ρ^2)
  have h₂ := min_le_right (1:ℝ) (M.ρ^2)
  linarith only [sq_nonneg (waveNorm (times S.A f)),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (waveNorm f)),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (waveNorm (dz f))),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (h * waveNorm (dx f)))]


end Corner.FlatForm
