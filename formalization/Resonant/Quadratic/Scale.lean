module
public import Resonant.Quadratic.Equation

@[expose] public noncomputable section
namespace Corner.Quadratic
open Set Filter Topology Metric
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 250000
variable {𝕜 : Type} [RCLike 𝕜]
variable {A : Type} [NormedCommRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A]

variable {s : 𝕜} {T : A →L[𝕜] A} {b y : A}

lemma bound : ∀ᶠ x in 𝓝 (0 : Input 𝕜 A), ‖root x‖ ≤ 2 * ‖x.2‖ := by
  have hc : ContinuousAt (fun x : Input 𝕜 A => ‖x.1‖ * ‖root x‖) 0 :=
    continuousAt_fst.norm.mul root_local.smooth.continuousAt.norm
  have h₁ := hc.eventually (Iic_mem_nhds (show ‖(0:Input 𝕜 A).1‖ *
    ‖root (0:Input 𝕜 A)‖ < 1/2 by simp))
  filter_upwards [h₁,solves] with x ht he
  have hh := (x.1.le_opNorm (root x ^ 2)).trans (mul_le_mul_of_nonneg_left
    (show ‖root x ^ 2‖ ≤ ‖root x‖ * ‖root x‖ by rw [sq]; exact norm_mul_le ..) (norm_nonneg _))
  have hp := mul_le_mul_of_nonneg_right (show ‖x.1‖ * ‖root x‖ ≤ 1/2 from ht) (norm_nonneg (root x))
  have hv := norm_sub_le x.2 (x.1 (root x ^ 2))
  rw [← eq_sub_of_add_eq he] at hv
  linarith only [hh,hp,hv]

def input (s : 𝕜) (T : A →L[𝕜] A) (b : A) : Input 𝕜 A := (s • T,s⁻¹ • b)
def answer (s : 𝕜) (T : A →L[𝕜] A) (b : A) : A := s • root (input s T b)

omit [CompleteSpace A] in
lemma scale_eq (s : 𝕜) (T : A →L[𝕜] A) (y : A) :
    s • (y + (s • T) (y^2)) = s • y + T ((s • y)^2) := by
  rw [smul_add,smul_apply,smul_pow,map_smul,smul_smul,sq s]

lemma equation (hs : s ≠ 0)
    (he : root (input s T b) + (s • T) ((root (input s T b))^2) = s⁻¹ • b) :
    answer s T b + T ((answer s T b)^2) = b := by
  rw [answer,← scale_eq s,he,smul_inv_smul₀ hs]

lemma estimate (hs : s ≠ 0)
    (he : ‖root (input s T b)‖ ≤ 2 * ‖s⁻¹ • b‖) :
    ‖answer s T b‖ ≤ 2 * ‖b‖ := by
  rw [answer,norm_smul]
  refine (mul_le_mul_of_nonneg_left he (norm_nonneg s)).trans_eq ?_
  rw [mul_left_comm,← norm_smul,smul_inv_smul₀ hs]

lemma identity (hs : s ≠ 0) (he : y + T (y^2) = b)
    (hr : root (s • T, s⁻¹ • y + (s • T) ((s⁻¹ • y)^2)) = s⁻¹ • y) :
    answer s T b = y := by
  have ht : s⁻¹ • y + (s • T) ((s⁻¹ • y)^2) = s⁻¹ • b := by
    apply smul_right_injective _ hs
    dsimp only
    rw [scale_eq s,smul_inv_smul₀ hs,he,smul_inv_smul₀ hs]
  rw [ht] at hr
  exact (congrArg (s • ·) hr).trans (smul_inv_smul₀ hs y)


/-- A common neighborhood for validity, analytic regularity and uniqueness
for all solutions with small scaled norm. -/
structure Good (s : 𝕜) (T : A →L[𝕜] A) (b : A) : Prop where
  smooth : ContDiffAt 𝕜 ω root (input s T b)
  solves : answer s T b + T ((answer s T b)^2) = b
  small : ‖answer s T b‖ ≤ 2 * ‖b‖

lemma on_input {ι : Type} {l : Filter ι} {S : ι → 𝕜} {L : ι → A →L[𝕜] A} {b : ι → A}
    (hs : ∀ᶠ i in l, S i ≠ 0)
    (ht : Tendsto (fun i => input (S i) (L i) (b i)) l (𝓝 0)) :
    ∀ᶠ i in l, Good (S i) (L i) (b i) := by
  filter_upwards [hs,ht.eventually regular,ht.eventually solves,ht.eventually bound]
    with i hi h₁ h₂ h₃
  exact ⟨h₁,equation hi h₂,estimate hi h₃⟩

lemma uniqueness : ∃ c > (0:ℝ), ∀ s : 𝕜, s ≠ 0 → ∀ T : A →L[𝕜] A,
    ‖s • T‖ < c → ∀ y : A, ‖s⁻¹ • y‖ < c → ∀ b, y + T (y^2) = b → answer s T b = y := by
  obtain ⟨c,hc,he⟩ := Metric.mem_nhds_iff.mp (recovers (𝕜 := 𝕜) (A := A))
  refine ⟨c,hc,fun s hs T ht y hy b hh => identity hs hh (@he (s • T,s⁻¹ • y) ?_)⟩
  rw [mem_ball,dist_zero_right,Prod.norm_def]
  exact max_lt ht hy

end Corner.Quadratic
