module
public import Resonant.PoleForm.Coercive

@[expose] public noncomputable section
namespace Corner.PoleInverse
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000


variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g f₁ f₂ g₁ g₂ : Wave} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (Block)
open Away (Regime)
variable {P : Revolution} {G : Block v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (Double Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : Double G K x R N D s σ Y T)
open Meridian Strip
open Rayleigh (energy)
open ModeCut (normE normE_sq mass_le)
open GroundBand (angularEnergy bounded_kinetic mass_weight)
open PolePath
variable {p : Plane} {u w e : graph S.A} {D₀ : ι → ℕ} {μ γ : ℝ}
variable (hs : S.L.potential = v.lower)
open ModeLocal (place Equation represented)
open ModeProduct (solve moment)
open PoleGap (Wide degree)
open PoleSource (force Sources)
open Quartic (Gap)
open PoleForm (changeOp Coercive cost cost_pos Difference)
variable {Q : Op S} {M' : Cylinder} {u₁ u₂ : graph S.A}

def Residual (M : Cylinder) (h : ℝ) (m : ℕ) (u : graph S.A) (C : ℝ) :=
  ∀ w, |(⟪w,operator S M h m u⟫_ℂ).re| ≤ C * normE M h w

lemma norm_rep {a : H} (hf : Rep a f) : ‖a‖ = Real.sqrt period * waveNorm f := by
  rw [hf.normalized,mul_div_cancel₀ _ (Real.sqrt_pos.mpr Meridian.positive).ne']

lemma place_rep (S : Scale) (hf : rapidWave f) : Rep (J S.A (place S f)) f := by
  rw [represented S hf]; exact read (Meridian.mem hf)

lemma norm_place (S : Scale) (hf : rapidWave f) :
    ‖J S.A (place S f)‖ = Real.sqrt period * waveNorm f :=
  norm_rep (place_rep S hf)

include hs in
lemma gap (hd : Strip.Valid M h) (hw : Wide v M h m) (hf : rapidWave f)
    (hg : CInverse v M h m f g) : h^4 * waveNorm g ≤ waveNorm f :=
  Quartic.norm_gap ((hd.bound S).data hs m) (Orbit.regular _ m) hf ⟨hg.1,hg.2.1⟩
    fun a e he => .inl (hw a e he).le

lemma represented_energy (hc : Coercive S M h) (hh : h ≤ 1) (hp : 0 < h)
    (hg : Equation M h m f u) (he : h^4 * ‖J S.A u‖ ≤ ‖rep f‖) :
    h^4 * normE M h u ≤ (cost S + 1) * ‖rep f‖ := by
  have ht := mul_le_mul_of_nonneg_left (PoleForm.energy_le hc hg) (pow_nonneg hp.le 4)
  rw [mul_add,mul_left_comm] at ht
  rw [add_mul,one_mul]
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_left he (cost_pos S).le)
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hp.le hh)))

include hs in
lemma dual (hv : Calibrated v) (hd : Strip.Valid M h) (hz : Gap v M h m)
    (hw : Wide v M h m) (hc : Coercive S M h) (hh : h ≤ 1) (hf : rapidWave f) :
    ∃ w : graph S.A, Equation M h m f w ∧
      h^4 * normE M h w ≤ (cost S + 1) * ‖rep f‖ := by
  have hi := ModeProduct.solved hv hd hz hf
  have he := ModeLocal.equation hd hs hf hi
  refine ⟨_,he,represented_energy hc hh hd.hp he ?_⟩
  rw [norm_place S hi.1,norm_rep (read (Meridian.mem hf)),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (gap hs hd hw hf hi) (Real.sqrt_nonneg _)

lemma mass (hd : Strip.Valid M h) (ha : 0 ≤ A) (hr : Residual M h m u A)
    (hf : Rep (J S.A u) f) (he : Equation M h m f w)
    (hw : h^4 * normE M h w ≤ (cost S + 1) * ‖rep f‖) :
    h^4 * ‖J S.A u‖ ≤ A * (cost S + 1) := by
  by_cases hu : u = 0
  · rw [hu,map_zero,norm_zero,mul_zero]
    have := cost_pos S; positivity
  have ht := hr w
  rw [PoleForm.symm (hd.symm S m),he,← hf.val,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re,
    abs_of_nonneg (sq_nonneg _)] at ht
  rw [← hf.val] at hw
  apply le_of_mul_le_mul_right _ (Meridian.norm_pos hu)
  linarith only [mul_le_mul_of_nonneg_left ht (pow_nonneg hd.hp.le 4),
    mul_le_mul_of_nonneg_left hw ha]

def loss (S : Scale) := 2 + cost S * (cost S + 1)

lemma loss_pos (S : Scale) : 0 < loss S := by have := cost_pos S; unfold loss; positivity

include hs in
theorem stable (hv : Calibrated v) (hd : Strip.Valid M h) (hz : Gap v M h m)
    (hw : Wide v M h m) (hc : Coercive S M h) (hh : h ≤ 1) (hf : rapidWave f)
    (hu : Rep (J S.A u) f) (ha : 0 ≤ A) (hr : Residual M h m u A) :
    h^4 * normE M h u ≤ loss S * A := by
  obtain ⟨w,he,hm⟩ := dual hs hv hd hz hw hc hh hf
  have ht := mass hd ha hr hu he hm
  have hy := PoleForm.residual_le hc ha (show |Rayleigh.energy (operator S M h m) u| ≤
    A * normE M h u from hr u)
  have hp := hd.hp
  refine (mul_le_mul_of_nonneg_left hy (pow_nonneg hp.le 4)).trans ?_
  rw [mul_add,mul_left_comm (h^4) (cost S)]
  exact (add_le_add (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hp.le hh))
    (mul_le_mul_of_nonneg_left ht (cost_pos S).le)).trans_eq (by unfold loss; ring)

end Corner.PoleInverse
