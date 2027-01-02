module
public import Resonant.WeightRank.Shift

@[expose] public noncomputable section
namespace Corner.WeightRank
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open SurfaceSpec (DataSet bounded)
open SurfaceSpec (μ)
variable {s : DataSet B 1 0 ρ} {q : DataSet B (h^2) V 1} {L M : ℝ} {U : Family N}

lemma bracket (hv : Calibrated v) {s : DataSet B 1 0 (alpha v B.d)}
    {A : SurfaceSpec.Expansion s} (ha : Sharp A)
    (hu : Reference v B.d B.D U) (hw : Expansion v B.d B.D U W) :
    ∃ C > 0, ∃ K > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ b ≥ (0:ℝ), C*(h+b) ≤ 1/2 →
      ∀ L, K*(h+b) ≤ (2*Real.pi*h)^(N-1)*L → Compare.Bracket v B.d B.D W h b L := by
  obtain ⟨K,hK,h₀⟩ := change_scale ha
  obtain ⟨C,hC,hβ⟩ := control hv B s.ne hu hw
  refine ⟨C,hC,K*(1+C),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,h₀] with h hh h₀ b hb h₁ L hL
  change 0 < h at hh
  let δ := C*(h+b)
  have hd : 0 ≤ δ := mul_nonneg hC.le (by positivity)
  change δ ≤ 1/2 at h₁
  obtain ⟨V,q,hm⟩ := Effective.dataset hv B s.ne hu hw hh
  obtain ⟨S⟩ := SurfaceSpec.expansion q
  have hp (y) (hy : y ∈ B.D) : |V y + alpha v B.d y| + b ≤ δ * alpha v B.d y := by
    rw [hm.first _ hy,sub_add_cancel,abs_mul,abs_of_pos hh]
    unfold δ
    linarith only [hh,mul_le_mul_of_nonneg_left (hβ _ hy) (add_nonneg hh.le hb),
      mul_nonneg hb (abs_nonneg (beta v B.d W y))]
  obtain ⟨hl,hr⟩ := shift A S hp hh ⟨hd,h₁⟩
  refine ⟨_,_,S.count hm bddAbove_Iic,S.count hm bddAbove_Iic,?_,?_⟩
  · have he := (abs_le.mp (h₀ (1-δ) ⟨by linarith,by linarith⟩)).1
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hd] at he
    have hm' : K*(h+δ) ≤ (2*Real.pi*h)^(N-1)*L := by
      unfold δ
      linarith only [hL,mul_nonneg hK.le hb]
    apply le_trans _ (Nat.cast_le.mpr hl)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (2*Real.pi*h)^(N-1) by positivity)
    rw [mul_sub,normalize hv B hh]
    linarith only [he,hm']
  have he := (abs_le.mp (h₀ (1+δ) ⟨by linarith,by linarith⟩)).2
  rw [add_sub_cancel_left,abs_of_nonneg hd] at he
  have hm' : K*(h+δ) ≤ (2*Real.pi*h)^(N-1)*L := by
    unfold δ
    linarith only [hL,mul_nonneg hK.le hb]
  apply le_trans (Nat.cast_le.mpr hr)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (2*Real.pi*h)^(N-1) by positivity)
  rw [mul_add,normalize hv B hh]
  linarith only [he,hm']

end Corner.WeightRank
