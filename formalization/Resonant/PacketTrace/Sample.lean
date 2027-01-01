module
public import Resonant.WaveFrame.Bound

@[expose] public noncomputable section
namespace Corner.PacketTrace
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
variable {A : SurfaceSpec.Expansion s} {E₀ : Finset ℕ} {θ : ℝ} {k : ℕ}
open Real (cos sin)
open scoped Real

lemma triangle {f g : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ i ∈ E₀, f i ^ 2 ≤ a^2) (hg : ∑ i ∈ E₀, g i ^ 2 ≤ b^2) :
    ∑ i ∈ E₀, (f i + g i)^2 ≤ (a+b)^2 := by
  have hfg : ∑ i ∈ E₀, f i * g i ≤ a*b :=
    (Real.sum_mul_le_sqrt_mul_sqrt E₀ f g).trans
      (mul_le_mul ((Real.sqrt_le_iff).mpr ⟨ha,hf⟩)
        ((Real.sqrt_le_iff).mpr ⟨hb,hg⟩) (by positivity) ha)
  simp only [add_sq,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith

lemma increments {c : ℕ → Line} {r : ℕ → ℝ}
    (hC : 0 ≤ C)
    (hc : ∀ I : Finset ℕ, ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc a 1,
      ∑ i ∈ I, (c i b - c i a)^2 ≤ (C*(b-a))^2)
    (ha : a ∈ Icc (0:ℝ) 1) (hr : ∀ i ∈ E₀, r i ∈ Icc a 1) :
    ∑ i ∈ E₀, (c i (r i) - c i a)^2 ≤ (C*(1-a))^2 := by
  induction E₀ using Finset.strongInductionOn generalizing a with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|hi
    · simpa using sq_nonneg (C*(1-a))
    obtain ⟨j,hj,hj'⟩ := I.exists_min_image r hi
    have hb := hr j hj
    have h₁ : ∑ i ∈ I, (c i (r i) - c i (r j))^2 ≤ (C*(1-r j))^2 := by
      rw [← Finset.add_sum_erase _ _ hj,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add]
      exact ih _ (Finset.erase_ssubset hj) ⟨ha.1.trans hb.1,hb.2⟩
        (fun i h => ⟨hj' _ (Finset.mem_of_mem_erase h),(hr _ (Finset.mem_of_mem_erase h)).2⟩)
    have ht := triangle (mul_nonneg hC (sub_nonneg.mpr hb.2))
      (mul_nonneg hC (sub_nonneg.mpr hb.1)) h₁ (hc I a ha _ hb)
    simp only [sub_add_sub_cancel,← mul_add] at ht
    exact ht

lemma sample {c : ℕ → Line} {r : ℕ → ℝ} (hC : 0 ≤ C)
    (hz : ∀ I : Finset ℕ, ∑ i ∈ I, c i 0 ^ 2 ≤ C^2)
    (hc : ∀ I : Finset ℕ, ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc a 1,
      ∑ i ∈ I, (c i b - c i a)^2 ≤ (C*(b-a))^2)
    (hr : ∀ i ∈ E₀, r i ∈ Icc (0:ℝ) 1) :
    ∑ i ∈ E₀, c i (r i)^2 ≤ (2*C)^2 := by
  have he := increments hC hc (a := 0) ⟨le_rfl,zero_le_one⟩ hr
  rw [sub_zero,mul_one] at he
  simpa [two_mul] using triangle hC hC he (hz E₀)

end Corner.PacketTrace
