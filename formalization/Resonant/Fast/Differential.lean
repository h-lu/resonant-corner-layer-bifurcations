module
public import Resonant.Fast.Mass

@[expose] public noncomputable section
namespace Corner.Fast
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}
open Zoom
variable {δ : ℝ}

variable {G₁ : ℝ → X B}
lemma forced_deriv (he : ∀ᶠ t in 𝓝 (0:ℝ), Forced (Z₁ t) (V₁ t) (G₁ t))
    (hz : HasDerivAt Z₁ z₀ 0) (hv : HasDerivAt V₁ v₀ 0) (hg : HasDerivAt G₁ g₀ 0) :
    Forced (Z₁ 0) v₀ (g₀ - z₀*V₁ 0) := by
  have h := (((hasDerivAt_const (0:ℝ) (1:X B)).sub hz).mul hv).add hg
  have hh := (S B).hasFDerivAt.comp_hasDerivAt _ h
  have ht := (hh.congr_of_eventuallyEq (he.mono fun _ h => h.symm)).unique hv
  simp only [Pi.sub_apply,zero_sub,neg_mul] at ht
  refine Eq.trans (congrArg (S B) ?_) ht
  abel

lemma unit_deriv (he : ∀ᶠ t in 𝓝 (0:ℝ), pair B (V₁ t) (V₁ t) = 1)
    (hv : HasDerivAt V₁ v₀ 0) : pair B (V₁ 0) v₀ = 0 := by
  have h := PulsePrep.general_product (pair B) hv hv
  have hi := h.unique ((hasDerivAt_const _ (1:ℝ)).congr_of_eventuallyEq he)
  rw [Folds.pair_comm v₀] at hi
  linarith

lemma potential_deriv (hh : 0 < h) (hz : DifferentiableAt ℝ Z₁ 0) :
    HasDerivAt (fun t => ((timeH h t)^2)⁻¹ • Z₁ t)
      ((h^2)⁻¹ • (deriv Z₁ 0 - (2:ℝ) • Z₁ 0)) 0 := by
  have ht : HasDerivAt (fun t => (timeH h t)^2) (2*h^2) 0 := by
    convert (time_deriv h 0).pow 2 using 1
    simp [timeH]
    ring
  have hp := ht.inv (by rw [time_zero]; positivity)
  refine (hp.smul hz.hasDerivAt).congr_deriv ?_
  simp only [Pi.inv_apply,time_zero,smul_sub,smul_smul]
  rw [sub_eq_add_neg,← neg_smul]
  congr 2
  field_simp

lemma projected (hs : LineAt h z₀ b v₀ r)
    (ho : pair B v₀ w₀ = 0)
    (hf : Forced z₀ w₀ ((a • v₀ + (b/h^2) • w₀) - f₀ * v₀)) :
    r*‖emb B w₀‖ ≤ |b| * ‖emb B w₀‖ + h^2*‖f₀‖ := by
  have he := forced_sub_proj hs.line.mode.fixed hf
  have hz : remove v₀ v₀ = 0 := by simp only [remove_apply,hs.unit,one_smul,sub_self]
  rw [remove_eq ho,add_sub_assoc,map_add,map_smul,hz,smul_zero,zero_add] at he
  have hi := (hs.line.bound _ _ ho he).trans
    (mul_le_mul_of_nonneg_left (remove_emb hs.unit _) hs.line.pos.le)
  have hh := hs.time
  have hr := hs.gap
  rw [div_mul_eq_mul_div,le_div_iff₀ hr,mul_comm] at hi
  rw [map_sub,map_smul] at hi
  refine hi.trans ?_
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans
    (add_le_add le_rfl (emb_mul f₀ v₀))) (sq_nonneg h)).trans_eq ?_
  rw [pair_one hs.unit,mul_one,norm_smul,Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg h)]
  field_simp



theorem frame_bound (hs : Drift.near B d U Φ h L T₀) :
    h^L/2 * ‖emb B (deriv (vecD B Φ) 0)‖ ≤
      ‖deriv (Drift.potential B d U h) 0 - (2:ℝ) • Drift.potential B d U h 0‖ := by
  have hh := hs.slice.pos
  have hn := unit_deriv (hs.mono fun _ ht => ht.line_at.unit) hs.vector.hasDerivAt
  let μ := fun t => Φ.b t/(timeH h t)^2
  have hb : DifferentiableAt ℝ μ 0 :=
    hs.eigen.div ((time_deriv h 0).differentiableAt.pow 2) (by rw [time_zero]; positivity)
  have hz := potential_deriv hh hs.pot
  have hq := forced_deriv hs.frame hz hs.vector.hasDerivAt (hb.hasDerivAt.smul hs.vector.hasDerivAt)
  have ht := hs.slice.line_at
  simp only [μ,time_zero,potD] at ht hq
  rw [add_comm] at hq
  have he := projected ht hn hq
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (h^2)⁻¹),
    mul_inv_cancel_left₀ (by positivity)] at he
  linarith only [he,mul_le_mul_of_nonneg_right hs.slice.center.le
    (norm_nonneg (emb B (deriv (vecD B Φ) 0))),
    mul_nonneg (Real.rpow_nonneg hh.le L) (norm_nonneg (emb B (deriv (vecD B Φ) 0)))]


end Corner.Fast
