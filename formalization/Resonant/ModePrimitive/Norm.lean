module
public import Resonant.ModePrimitive.Integral

@[expose] public noncomputable section
namespace Corner.ModePrimitive
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Rungs (symbol weight_nn weight_sum mass_sum)
open Rayleigh (energy)
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b c r s h C t D A B ε γ δ η ρ : ℝ} {i j n m k l : ℕ} {σ τ : Bool}
  {u w y x : graph S.A} {p q : Meridian.Index} {I K I₁ I₂ : Set Meridian.Index}
  {f g e : Wave} {α β : ℂ} {z : ℤ} {T : Op S}
open ModeCut
open SlowEnergy (Thin price price_nn)
variable {f₁ g₁ f₂ g₂ : Wave}

lemma congr_lift (S : Scale) (hf : rapidWave f) (hg : rapidWave g) (he : f = g) :
    Meridian.lift S hf = Meridian.lift S hg := by subst g; rfl

lemma Primitive.coefficient (H : Primitive S I z f g) (q : Meridian.Index) :
    ModeCut.coeff (Meridian.lift S H.rapid) q =
      (shift q.2 - shift z) * ModeCut.coeff (Meridian.lift S H.smooth) q := by
  have he := coeff_x S H.smooth q
  have hh : Meridian.lift S (dx_rapid H.smooth) =
      Meridian.lift S H.rapid + shift z • Meridian.lift S H.smooth := by
    rw [← ModePrimitive.smul S H.smooth,← ModePrimitive.add S H.rapid (smul_rapid H.smooth _)]
    exact congr_lift S _ _ H.dx_eq
  rw [hh,coeff_add,show ModeCut.coeff (shift z • Meridian.lift S H.smooth) q =
      shift z * ModeCut.coeff (Meridian.lift S H.smooth) q by
      rw [ModeCut.coeff,ModeCut.coeff,map_smul,inner_smul_right]] at he
  linear_combination he

lemma Primitive.amount_le (H : Primitive S I z f g) (ha : Far I z D) (hd : 0 < D)
    (q : Meridian.Index) :
    D^2 * amount S (Meridian.lift S H.smooth) q ≤ amount S (Meridian.lift S H.rapid) q := by
  by_cases hq : q ∈ I
  · change D^2 * (‖ModeCut.coeff _ q‖^2 / period) ≤ ‖ModeCut.coeff _ q‖^2 / period
    rw [H.coefficient,norm_mul,distance,mul_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le (ha q hq) _) (sq_nonneg _))
      Meridian.positive.le
  have he := off_span H.support hq
  have hb : amount S (Meridian.lift S H.smooth) q = 0 := by
    rw [amount,show ⟪_,_⟫_ℂ = 0 from he]
    simp
  rw [hb,mul_zero]
  exact amount_nonneg ..

theorem Primitive.bound (H : Primitive S I z f g) (ha : Far I z D) (hd : 0 < D)
    (M : Cylinder) (h : ℝ) :
    D * normE M h (Meridian.lift S H.smooth) ≤ normE M h (Meridian.lift S H.rapid) := by
  apply le_of_sq_le_sq _ (nn ..)
  rw [mul_pow,normE_sq,normE_sq]
  apply hasSum_le _ ((weight_sum M h _).mul_left (D^2)) (weight_sum ..)
  intro q
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (H.amount_le ha hd q) (zero_le_one.trans (Rungs.coeff_pos ..))

lemma Primitive.reduce (H : Primitive S I z f g) (ha : Far I z D) (hd : 0 < D)
    (M : Cylinder) (h : ℝ) :
    normE M h (Meridian.lift S H.smooth) ≤ D⁻¹ * normE M h (Meridian.lift S H.rapid) :=
  (le_inv_mul_iff₀ hd).mpr (H.bound ha hd M h)

end Corner.ModePrimitive
