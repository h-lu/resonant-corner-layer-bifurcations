module
public import Resonant.WeightRank.Volume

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

lemma power_lip (n : ℕ) :
    ∃ K > 0, ∀ z ∈ Icc (1/2:ℝ) 2, |z^n-1| ≤ K*|z-1| := by
  have he : ContDiff ℝ 1 (fun z : ℝ => z^n) := contDiff_id.pow _
  obtain ⟨K,hK⟩ := (he.locallyLipschitz.locallyLipschitzOn (s := Icc (1/2:ℝ) 2)).exists_lipschitzOnWith_of_compact isCompact_Icc
  refine ⟨(K:ℝ)+1,by positivity,fun z hz => ?_⟩
  have h := hK.norm_sub_le hz (y := 1) ⟨by norm_num,one_le_two⟩
  simp only [one_pow,Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by simp) (abs_nonneg _))

lemma change_scale {A : SurfaceSpec.Expansion s} (ha : Sharp A) :
    ∃ K > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z ∈ Icc (1/2:ℝ) 2,
      |(2*Real.pi*h)^(N-1) * (count A (h/z):ℝ) - mass B ρ| ≤ K*(h+|z-1|) := by
  obtain ⟨C,hC,hc⟩ := ha
  obtain ⟨ε,hε,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hc
  obtain ⟨L,hL,hl⟩ := power_lip (N-1)
  have hm := mass_pos s
  refine ⟨2^(N-1)*(C*2)+L*mass B ρ,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hε))]
    with h h₀ h₁ z hz
  change 0 < h at h₀
  change h < ε/2 at h₁
  have h₂ : 0 < z := by linarith [hz.1]
  have h₃ : h/z ≤ 2*h := (div_le_iff₀ h₂).mpr (by nlinarith [hz.1])
  have hr : |(2*Real.pi*(h/z))^(N-1) * (count A (h/z):ℝ) - mass B ρ| ≤ C*(h/z) :=
    hh ⟨by positivity,by linarith⟩
  have he : (2*Real.pi*h)^(N-1) * (count A (h/z):ℝ) - mass B ρ =
      z^(N-1) * ((2*Real.pi*(h/z))^(N-1) * (count A (h/z):ℝ) - mass B ρ)
      + (z^(N-1)-1)*mass B ρ := by
    rw [show 2*Real.pi*h = z * (2*Real.pi*(h/z)) by field_simp,mul_pow]
    ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hm,abs_of_pos (pow_pos h₂ _)]
  have hu := mul_le_mul (pow_le_pow_left₀ h₂.le hz.2 (N-1))
    (hr.trans (mul_le_mul_of_nonneg_left h₃ hC.le)) (abs_nonneg _) (by positivity)
  have hv := mul_le_mul_of_nonneg_right (hl z hz) hm.le
  linarith only [hu,hv,show 0 ≤ L*mass B ρ*h by positivity,
    show 0 ≤ (2:ℝ)^(N-1)*(C*2)*|z-1| by positivity]

end Corner.WeightRank
