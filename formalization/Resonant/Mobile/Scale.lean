module
public import Resonant.Mobile.Choice

@[expose] public noncomputable section
namespace Corner.Mobile
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d e : Data N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Data N)} {U V : Refs N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K ε : ℝ}
  {Y : Directions N} {A : Corner.Jets N} {χ χb δ : Line} {Φ Ψ : E N → E N}
open Physical Outside Locality Nonlinear Folds Reduce
variable {B B' : Base N} {F G : Family N} {C M : ℝ}

namespace Sheet
variable (H : Sheet v S U)
include H

lemma lower (hδ : Flat δ) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D →
      ∀ F : Family N, Chosen d (U d D) h δ (F h) → Counting.Lower d F c C h := by
  obtain ⟨c,hc,C,hC,hw⟩ := H.weights
  refine ⟨c,hc,C+1,by positivity,?_⟩
  filter_upwards [hw,H.regular,flat_two hδ 0,self_mem_nhdsWithin]
    with t ht hr hd' hp d hd D hD F hf
  rw [Real.rpow_zero] at hd'
  exact hf.lower (H.smooth.1 _ hd) (hr _ hd _ hD).1 hp hc hC (fun x hx =>
    (ht d hd D hD x hx).1) hd'

lemma number (hδ : Flat δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ B : Base N, B.d ∈ S → ∀ D, Label B.d D →
      ∀ F : Family N, Chosen B.d (U B.d D) h δ (F h) →
      ∀ A : Resolution B h (F h), ∀ j, A.val j ≤ 1 → 2*((j:ℝ)+1)*h^(N+1) < 1 := by
  obtain ⟨c,hc,C,hC,h⟩ := H.lower hδ
  filter_upwards [h,Mobile.number H.smooth hc hC] with t ht hi B hd D hD F hf
  exact hi _ hd F (ht _ hd _ hD F hf)

lemma bound :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D → ∀ x ∈ d.closed,
      h*|Z d (U d D) h x| ≤ C ∧ h*|Virial.drift d (U d D) h x| ≤ C := by
  obtain ⟨_,_,C,hC,hw⟩ := H.weights
  obtain ⟨b,hb,h⟩ := gaps H.smooth 0
  refine ⟨C*(1+b),by positivity,?_⟩
  filter_upwards [hw,Ioo_mem_nhdsGT one_pos] with t ht hp d hd D hD x hx
  have hq := h _ hd _ hx
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hq
  have he (i : ℕ) (hi : i ≤ 1) := (ht d hd D hD x hx).2 i hi
  have hi : t * (C * weight d t x) ≤ C*(1+b) := by
    rw [mul_left_comm,weight,mul_add,mul_one,mul_div_cancel₀ _ hp.1.ne']
    exact mul_le_mul_of_nonneg_left (add_le_add hp.2.le hq) hC.le
  have h₀ := (he 0 (by decide)).1
  simp only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one] at h₀
  exact ⟨(mul_le_mul_of_nonneg_left h₀ hp.1.le).trans hi,
    (mul_le_mul_of_nonneg_left (he 1 le_rfl).1 hp.1.le).trans hi⟩

lemma scaled (hδ : Flat δ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D →
      ∀ F : Family N, Chosen d (U d D) h δ (F h) →
      (∀ x ∈ d.closed, h*|Z d F h x| ≤ C) ∧
      ∀ a ≤ 1, Level d h (F h) a → |a| ≤ C := by
  obtain ⟨c,hc,L,hL,h⟩ := H.lower hδ
  obtain ⟨K,hK,hz⟩ := H.bound
  refine ⟨max L (K+1),by positivity,?_⟩
  filter_upwards [h,hz,flat_two hδ 0,H.regular,Ioo_mem_nhdsGT one_pos]
    with t ht he h₀ hr hp d hd D hD F hf
  rw [Real.rpow_zero] at h₀
  have hb := ht d hd D hD F hf
  constructor
  · intro x hx
    have hi := mul_le_mul_of_nonneg_left ((abs_sub_abs_le_abs_sub
      (Z d F t x) (Z d (U d D) t x)).trans ((hf.close hp.1 hx).trans h₀)) hp.1.le
    exact le_trans (by linarith [(he _ hd _ hD x hx).1,hp.2]) (le_max_right ..)
  rintro a ha ⟨u,hu⟩
  have h₁ : -L ≤ a := by
    apply mode_floor hb.geom hp.1 (hf.reg hb.geom (hr d hd D hD).1).1 hu
    intro x hx
    have h₂ := mul_pos hc (zero_lt_one.trans_le (Counting.weight_ge hp.1 d x))
    linarith [hb.low x hx]
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left ..)).trans h₁,
    ha.trans (le_max_of_le_right (by linarith))⟩

end Sheet

end Corner.Mobile
