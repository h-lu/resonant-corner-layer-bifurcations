module
public import Resonant.PoleForm.Weight

@[expose] public noncomputable section
namespace Corner.PoleForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000


variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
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

variable {Q Q' : Op S}

lemma symm (hQ : Strip.Symmetric Q) (u w : graph S.A) :
    (⟪u,Q w⟫_ℂ).re = (⟪w,Q u⟫_ℂ).re := by
  rw [← hQ,← inner_conj_symm (𝕜 := ℂ) (Q u) w,Complex.conj_re]

lemma symmetric_sub (ha : Strip.Symmetric Q) (hb : Strip.Symmetric Q') :
    Strip.Symmetric (Q-Q') := by
  intro u w
  rw [sub_apply,sub_apply,inner_sub_left,inner_sub_right,
    ha,hb]

lemma add (hQ : Strip.Symmetric Q) (u w : graph S.A) :
    energy Q (u+w) = energy Q u + energy Q w + 2*(⟪u,Q w⟫_ℂ).re := by
  simp only [energy,map_add,inner_add_right,inner_add_left,Complex.add_re]
  rw [symm hQ w u]
  ring

lemma sub (hQ : Strip.Symmetric Q) (u w : graph S.A) :
    energy Q (u-w) = energy Q u + energy Q w - 2*(⟪u,Q w⟫_ℂ).re := by
  simp only [energy,map_sub,inner_sub_right,inner_sub_left,Complex.sub_re]
  rw [symm hQ w u]
  ring

def form (S : Scale) (M : Cylinder) (h : ℝ) := plus S (central S M h) S.d

lemma hermitian (S : Scale) (M : Cylinder) (h : ℝ) : Strip.Symmetric (form S M h) :=
  symm_plus (symmetric_central S M h) _

lemma representation (M : Cylinder) (h : ℝ) (u : graph S.A) :
    Rungs.weight M h u = energy (form S M h) u := (Rayleigh.energy_add ..).symm

lemma parallelogram (M : Cylinder) (h : ℝ) (u w : graph S.A) :
    Rungs.weight M h (u+w) + Rungs.weight M h (u-w) =
      2 * (Rungs.weight M h u + Rungs.weight M h w) := by
  simp only [representation,add (hermitian S M h),sub (hermitian S M h)]
  ring

lemma rescale (M : Cylinder) (h a : ℝ) (u : graph S.A) :
    Rungs.weight M h ((a:ℂ) • u) = a^2 * Rungs.weight M h u := by
  simp only [representation,energy,map_smul,inner_scale_right,inner_scale_left,
    Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma polar (hQ : Strip.Symmetric Q)
    (he : ∀ u : graph S.A, |energy Q u| ≤ C * Rungs.weight M h u) (u w : graph S.A) :
    2 * |(⟪u,Q w⟫_ℂ).re| ≤ C * (Rungs.weight M h u + Rungs.weight M h w) := by
  have hi := (abs_sub _ _).trans (add_le_add (he (u+w)) (he (u-w)))
  rw [← mul_add,parallelogram,add hQ,sub hQ,
    show ∀ a b : ℝ, a + 2*b - (a - 2*b) = 4*b by intros; ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at hi
  linarith only [hi]

lemma cross (hQ : Strip.Symmetric Q)
    (he : ∀ u : graph S.A, |energy Q u| ≤ C * Rungs.weight M h u) (u w : graph S.A) :
    |(⟪u,Q w⟫_ℂ).re| ≤ C * normE M h u * normE M h w := by
  by_cases hu : u = 0
  · simp [hu,normE,Rungs.weight_eq]
  by_cases hw : w = 0
  · simp [hw,normE,Rungs.weight_eq]
  have ha := (Meridian.norm_pos hu).trans_le (mass_le M h u)
  have hb := (Meridian.norm_pos hw).trans_le (mass_le M h w)
  have hi := polar hQ he ((normE M h w:ℂ) • u) ((normE M h u:ℂ) • w)
  rw [rescale,rescale] at hi
  simp only [← normE_sq,map_smul,inner_scale_right,inner_scale_left,Complex.conj_ofReal,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,abs_mul,
    abs_of_pos ha,abs_of_pos hb] at hi
  apply le_of_mul_le_mul_left _ (show 0 < 2 * normE M h u * normE M h w by positivity)
  linarith only [hi]

lemma triangle (M : Cylinder) (h : ℝ) (u w : graph S.A) :
    normE M h (u+w) ≤ normE M h u + normE M h w := by
  have he (a : graph S.A) : |energy (form S M h) a| ≤ 1 * Rungs.weight M h a := by
    rw [← representation,abs_of_nonneg (Rungs.weight_nn ..),one_mul]
  have hi := cross (hermitian S M h) he u w
  apply le_of_sq_le_sq _ (add_nonneg (ModeCut.nn ..) (ModeCut.nn ..))
  rw [normE_sq,representation,add (hermitian S M h),← representation,← representation,
    add_sq,normE_sq,normE_sq]
  linarith only [(le_abs_self _).trans hi]

end Corner.PoleForm
