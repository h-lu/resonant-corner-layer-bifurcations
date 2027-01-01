module
public import Resonant.AngularCut.Graph

@[expose] public noncomputable section
namespace Corner.AngularCut
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d₀ A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
open SmallBand
open Carrier (Circular)
variable {U V : Wave} {F G : Line} {d d₁ d₂ : ℝ → ℂ} {e e₁ e₂ : Meridian.H}
open GroundSlice
open SmallEnergy
variable {u' w' w'' f' : graph S.A} {R : Strip.Field}

lemma norm_inner (e : Meridian.H) : (⟪e,e⟫_ℂ).re = ‖e‖^2 := by
  rw [inner_self_eq_norm_sq_to_K]
  exact (congrArg Complex.re (Complex.ofReal_pow ‖e‖ 2).symm).trans (Complex.ofReal_re _)

lemma square_act (H : Window F) (e : Meridian.H) :
    (⟪act F (act F e),e⟫_ℂ).re = ‖act F e‖^2 := by rw [H.move,norm_inner]

lemma kinetic (H : Window F) (hw : Mask F w w') (hy : Mask F w' w'') :
    (⟪X S.A w'',X S.A w⟫_ℂ).re = ‖X S.A w'‖^2 - ‖act (deriv F) (J S.A w)‖^2 := by
  rw [hy.x,hw.val,inner_add_left,H.move,show act (deriv F) (act F (J S.A w)) = act F (act (deriv F) (J S.A w)) from H.first.commutes H.good _,H.move,hw.x,
    inner_add_left,Complex.add_re,Complex.add_re,real_add_sq,norm_inner]
  have he : (⟪act (deriv F) (J S.A w),act F (X S.A w)⟫_ℂ).re =
      (⟪act F (X S.A w),act (deriv F) (J S.A w)⟫_ℂ).re := by
    rw [← inner_conj_symm (𝕜 := ℂ),Complex.conj_re]
  linarith only [he]

lemma center (H : Window F) (hw : Mask F w w') (hy : Mask F w' w'') (M : Cylinder) (h : ℝ) :
    cross (central S M h) w'' w = energy (central S M h) w' -
      (h*M.ρ)^2 * ‖act (deriv F) (J S.A w)‖^2 := by
  have hz : (⟪Meridian.Z S.A w'',Meridian.Z S.A w⟫_ℂ).re = ‖Meridian.Z S.A w'‖^2 := by
    rw [hy.z,hw.z,square_act H]
  have hb : (⟪Meridian.B S.A w'',Meridian.B S.A w⟫_ℂ).re = ‖Meridian.B S.A w'‖^2 := by
    rw [hy.normal,hw.normal,square_act H]
  have hj : (⟪J S.A w'',J S.A w⟫_ℂ).re = ‖J S.A w'‖^2 := by rw [hy.val,hw.val,square_act H]
  simp only [GroundBand.cross,energy,central,add_apply,smul_apply,inner_add_right,
    inner_scale_right,square_pair,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,norm_inner,hz,hb,hj,kinetic H hw hy]
  ring

lemma formula (H : Window F) (G₀ : Ground v S γ) (hf : Bottom f) (hr : Rest w)
    (hw : Mask F w w') (hy : Mask F w' w'') (M : Cylinder) (h : ℝ) (m : ℕ) :
    cross (operator S M h m) w'' (f+w) = energy (central S M h) w' -
      (h*M.ρ)^2 * ‖act (deriv F) (J S.A w)‖^2 +
      cross (patch S M h) w'' (f+w) + (h*m)^2 * ‖J S.A w'‖^2 := by
  have ht := hy.rest H (hw.rest H hr)
  have hm : (⟪J S.A w'',J S.A w⟫_ℂ).re = ‖J S.A w'‖^2 := by rw [hy.val,hw.val,square_act H]
  have he := center H hw hy M h
  have hz := hf.central_zero ht G₀ M h
  simp only [GroundBand.cross,operator,plus_pair,add_apply,map_add,inner_add_right,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hm,
    hf.mass_zero ht G₀ M] at he hz ⊢
  linarith only [he,hz]

end Corner.AngularCut
