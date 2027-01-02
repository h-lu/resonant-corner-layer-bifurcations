module
public import Resonant.GroundBand.Orthogonal

@[expose] public noncomputable section
namespace Corner.GroundBand
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T U : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}

def cross (T : Op S) (u w : graph S.A) := (⟪u,T w⟫_ℂ).re

lemma cross_eq (ht : Symmetric T) (u w : graph S.A) : cross T u w = cross T w u := by
  rw [cross,cross,← ht,← inner_conj_symm (𝕜 := ℂ) (T u) w,Complex.conj_re]

lemma expand (ht : Symmetric T) (f w : graph S.A) :
    energy T (f+w) = energy T f + energy T w + 2 * cross T w f := by
  have he := cross_eq ht f w
  simp only [energy,cross,map_add,inner_add_left,inner_add_right,Complex.add_re] at he ⊢
  linarith only [he]

lemma Split.central_zero (H : Split S M h γ f w) :
    cross (central S M h) w f = 0 := by
  have he := H.energy_add
  rw [expand (symmetric_central _ _ _)] at he
  linarith

lemma Split.mass_zero (H : Split S M h γ f w) :
    (⟪J S.A w,J S.A f⟫_ℂ).re = 0 := by
  have he := H.mass_add
  rw [Rayleigh.mass,map_add,norm_add_sq (𝕜 := ℂ)] at he
  rw [Rayleigh.mass,Rayleigh.mass] at he
  rw [← inner_conj_symm (𝕜 := ℂ),Complex.conj_re]
  change ‖J S.A f‖^2 + 2 * (⟪J S.A f,J S.A w⟫_ℂ).re + ‖J S.A w‖^2 = _ at he
  linarith

def margin (S : Scale) (γ : ℝ) := γ / (8 * Rungs.radius S γ)

lemma margin_pos (G : Ground v S γ) : 0 < margin S γ :=
  div_pos G.pos (mul_pos (by norm_num) (radius_pos G))

lemma margin_le (G : Ground v S γ) : margin S γ ≤ 1/8 := by
  rw [margin,div_le_iff₀ (mul_pos (by norm_num) (radius_pos G)),Rungs.radius]
  linarith [abs_nonneg S.d]

lemma Split.reserve (H : Split S M h γ f w) (G : Ground v S γ) :
    8 * margin S γ * Rungs.weight M h w ≤ energy (central S M h) w := by
  have hm : 0 ≤ Rayleigh.mass w := sq_nonneg _
  have he := H.2.2
  rw [margin,← mul_div_assoc,div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos (by norm_num) (radius_pos G)),Rungs.weight,Rungs.radius]
  nlinarith only [mul_le_mul_of_nonneg_right he (abs_nonneg S.d),
    mul_le_mul_of_nonneg_left (le_abs_self S.d) (mul_nonneg G.pos.le hm)]

structure Compressed (M : Cylinder) (h : ℝ) (T : Op S) (C : ℝ) : Prop where
  pos : 0 < C
  symm : Symmetric T
  general : ∀ u, |energy T u| ≤ C * Rungs.weight M h u
  compressed : ∀ f ∈ GroundBand.first S, |energy T f| ≤ C*h^2 * Rungs.weight M h f
  mixed : ∀ f ∈ GroundBand.first S, ∀ w, |cross T w f| ≤
    C*h * Real.sqrt (Rungs.weight M h f) * Real.sqrt (Rungs.weight M h w)

def loss (C η : ℝ) := C+C^2/η

lemma loss_pos (hc : 0 < C) (he : 0 < η) : 0 < loss C η := by
  unfold loss
  positivity

lemma Compressed.young (H : Compressed M h T C) (he : 0 < η) (hf : f ∈ first S) (w : graph S.A) :
    2 * |cross T w f| ≤ C^2/η * h^2 * Rungs.weight M h f + η * Rungs.weight M h w := by
  apply le_trans (mul_le_mul_of_nonneg_left (H.mixed f hf w) two_pos.le)
  apply le_of_mul_le_mul_left _ he
  have hz := sq_nonneg (C*h*Real.sqrt (Rungs.weight M h f) - η*Real.sqrt (Rungs.weight M h w))
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt (weight_nn ..),mul_pow,Real.sq_sqrt (weight_nn ..)] at hz
  field_simp
  linarith only [hz]

end Corner.GroundBand
