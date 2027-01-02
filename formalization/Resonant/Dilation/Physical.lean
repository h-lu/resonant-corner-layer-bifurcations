module
public import Resonant.Dilation.Expansion
public import Resonant.Scalar.Scale

@[expose] public noncomputable section
namespace Corner.Dilation
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 380000
open Germ Quadratic ScalarModel
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {p : Param A} {s t : ℝ}

variable {d m b : ℝ} {T : A →L[ℝ] A} {v e : A} {l : A →L[ℝ] ℝ}

omit [CompleteSpace A] in
lemma constant_term (hd : d ≠ 0) (hm : m ≠ 0) :
    (m*d^5)^2 * ScalarModel.shift (scaled d m b T v e l) = m*l e := by
  change (m*d^5)^2 * (l e / (m*d^10)) = _
  field_simp

omit [CompleteSpace A] in
lemma square_term (hd : d ≠ 0) (hm : m ≠ 0) :
    let p := scaled d m b T v e l
    (m*d^5)^2 * test p (δ p^3 • force p^2) = m*l ((T e)^2) := by
  change (m*d^5)^2 * ((d/m) • l) (d^3 • (-(d^7)⁻¹ • T e)^2) = _
  simp only [smul_apply,smul_pow,map_smul,smul_eq_mul]
  field_simp

omit [CompleteSpace A] in
lemma slope_term (hd : d ≠ 0) (hm : m ≠ 0) :
    let p := scaled d m b T v e l
    (m*d^5) * (p.2/2 + test p (vec p * force p)) = b/2 - l (v*T e) := by
  change (m*d^5) * (b/(m*d^5)/2 + ((d/m) • l) ((d • v) * (-(d^7)⁻¹ • T e))) = _
  simp only [smul_apply,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul]
  field_simp
  ring

omit [CompleteSpace A] in
lemma quadratic (hd : d ≠ 0) (hm : m ≠ 0) :
    (m*d^5)^2 * principal (scaled d m b T v e l) =
      m * l ((T e)^2) - (b/2 - l (v*T e))^2 := by
  rw [principal,mul_sub,square_term hd hm,← mul_pow,slope_term hd hm]

def dilate (p : Param A) (s : ℝ) : Param A × ℝ := (shrink p s⁻¹,s)

omit [CompleteSpace A] in
lemma recover (p : Param A) (hs : s ≠ 0) :
    shrink (dilate p s).1 (dilate p s).2 = p := by
  simp [dilate,shrink,smul_smul,hs]

theorem physical : ∃ Q : Param A × ℝ → ℝ, ContDiffAt ℝ ω Q 0 ∧
    ∀ᶠ z : Param A × ℝ in 𝓝 0, ∀ (d m b : ℝ) (T : A →L[ℝ] A) (v e : A) (l : A →L[ℝ] ℝ),
      d ≠ 0 → m ≠ 0 → z.2 ≠ 0 → z = dilate (scaled d m b T v e l) z.2 →
      (m*d^5)^2 * (form A).value (scaled d m b T v e l) =
        m*l e + (m*l ((T e)^2) - (b/2 - l (v*T e))^2) + z.2^3*((m*d^5)^2 * Q z) := by
  obtain ⟨Q,hQ,he⟩ := expansion (A := A)
  refine ⟨Q,hQ,?_⟩
  filter_upwards [he] with z hz d m b T v e l hd hm hs hu
  have h := hz hs
  have hr : shrink z.1 z.2 = scaled d m b T v e l := by
    rw [hu]
    exact recover _ hs
  rw [hr] at h
  rw [h,mul_add,mul_add,constant_term hd hm,quadratic hd hm]
  ring


end Corner.Dilation
