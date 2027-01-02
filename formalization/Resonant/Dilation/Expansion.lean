module
public import Resonant.Dilation.Value

@[expose] public noncomputable section
namespace Corner.Dilation
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 380000
open Germ Quadratic ScalarModel
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {p : Param A} {s t : ℝ}

def center (p : Param A) := -(p.2/2 + test p (vec p * force p))

def principal (p : Param A) :=
  test p (δ p^3 • force p^2) - (p.2/2 + test p (vec p * force p))^2

lemma polynomial (p : Param A) (t : ℝ) :
    f (transfer p 0,t) = principal p + (t-center p)^2 := by
  have he : Z (transfer p 0,t) = force p := by
    change force p - (0:ℝ) • op p (W (transfer p 0,t)^2) = _
    rw [zero_smul,sub_zero]
  rw [f,change,he]
  change 0 + p.2 * t + t^2 + test p ((2*t) • (vec p * force p) + δ p^3 • force p^2) = _
  rw [map_add,map_smul,smul_eq_mul,principal,center]
  ring

lemma critical (p : Param A) : dx f (transfer p 0,center p) = 0 := by
  simp only [dx,polynomial]
  simp

lemma closed_value : ∀ᶠ p in 𝓝 (0:Param A), (form A).value (transfer p 0) = principal p := by
  have ht : Tendsto (fun p : Param A => (transfer p 0,center p)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (center (A := A)) := by unfold center test vec force; fun_prop
    have he : center (0:Param A) = 0 := by simp [center,test]
    exact (transfer_loc.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)).prodMk_nhds
      (by simpa only [he] using hc.tendsto 0)
  filter_upwards [ht.eventually (form A).crit.unique] with p hp
  have he : (form A).c (transfer p 0) = center p := hp (critical p)
  rw [Morse.value,Germ.minimum,he,polynomial,sub_self]
  ring

omit [CompleteSpace A] in
lemma homogeneous (p : Param A) (s : ℝ) : principal (shrink p s) = s^2 * principal p := by
  change test p (δ p^3 • (s • force p)^2) -
    (s*p.2/2 + test p (vec p * (s • force p)))^2 = _
  rw [smul_pow,smul_comm (δ p^3),mul_smul_comm,map_smul,map_smul,principal]
  simp only [map_smul,smul_eq_mul]
  ring

/-- The analytic remainder factors a full third power in the common dilation. -/
theorem expansion : ∃ Q : Param A × ℝ → ℝ, ContDiffAt ℝ ω Q 0 ∧
    ∀ᶠ z : Param A × ℝ in 𝓝 0, z.2 ≠ 0 →
      (form A).value (shrink z.1 z.2) =
        ScalarModel.shift (shrink z.1 z.2) + principal (shrink z.1 z.2) + z.2^3 * Q z := by
  have hh : ContDiffAt ℝ ω (fun z : Param A × ℝ => (form A).value (transfer z.1 z.2)) 0 :=
    ContDiffAt.comp (g := (form A).value) 0
      (by simp only [Prod.fst_zero,Prod.snd_zero,transfer_zero]; exact (form A).reg f_reg)
      transfer_reg.contDiffAt
  obtain ⟨Q,hQ,he⟩ := Germ.divide hh.analyticAt
  refine ⟨Q,hQ.contDiffAt,?_⟩
  filter_upwards [value,he,(continuous_fst.tendsto _).eventually closed_value] with z hv hd hc hn
  rw [hv hn,homogeneous,hd,hc]
  change _ = z.2 * ScalarModel.shift z.1 + _ + _
  ring


end Corner.Dilation
