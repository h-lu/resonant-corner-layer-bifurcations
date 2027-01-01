module
public import Resonant.Dilation.Wave

@[expose] public noncomputable section
namespace Corner.Dilation
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 380000
open Germ Quadratic ScalarModel
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {p : Param A} {s t : ℝ}

lemma correction : ∀ᶠ z in 𝓝 (0:Triple A), change (outer z) = z.1.2^2 • change (innerArg z) := by
  filter_upwards [response] with z he
  rw [change,he,change]
  change (2*(z.1.2*z.2)) • (vec z.1.1 * (z.1.2 • Z (innerArg z))) +
    δ z.1.1^3 • (z.1.2 • Z (innerArg z))^2 =
    z.1.2^2 • ((2*z.2) • (vec z.1.1 * Z (innerArg z)) + δ z.1.1^3 • Z (innerArg z)^2)
  rw [mul_smul_comm,smul_pow]
  module

lemma function_eq : ∀ᶠ z in 𝓝 (0:Triple A), f (outer z) =
    z.1.2 * ScalarModel.shift z.1.1 + z.1.2^2 * f (innerArg z) := by
  filter_upwards [correction] with z he
  rw [f,he,f]
  change z.1.2 * ScalarModel.shift z.1.1 + z.1.2*z.1.1.2*(z.1.2*z.2) + (z.1.2*z.2)^2 +
    test z.1.1 (z.1.2^2 • change (innerArg z)) =
    z.1.2 * ScalarModel.shift z.1.1 + z.1.2^2 * (0 + z.1.1.2*z.2 + z.2^2 +
      test z.1.1 (change (innerArg z)))
  rw [map_smul,smul_eq_mul]
  ring

lemma derivative_eq : ∀ᶠ z in 𝓝 (0:Triple A), dx f (outer z) * z.1.2 =
    z.1.2^2 * dx f (innerArg z) := by
  filter_upwards [function_eq.eventually_nhds,outer_loc.eventually (f_reg.eventually (by simp)),
    inner_loc.eventually (f_reg.eventually (by simp))] with z he ho hi
  have dh := (x_smooth (x := (outer z).1) (y := (outer z).2) ho).differentiableAt (by simp)
  have dk := (x_smooth (x := (innerArg z).1) (y := (innerArg z).2) hi).differentiableAt (by simp)
  have ht : Tendsto (fun t => (z.1,t)) (𝓝 z.2) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hc : HasDerivAt (fun t => f (outer (z.1,t))) (dx f (outer z)*z.1.2) z.2 := by
    simpa only [mul_one] using! dh.hasDerivAt.comp z.2 ((hasDerivAt_id' z.2).const_mul z.1.2)
  exact hc.unique (((dk.hasDerivAt.const_mul (z.1.2^2)).const_add
    (z.1.2 * ScalarModel.shift z.1.1)).congr_of_eventuallyEq (ht.eventually he))

lemma value : ∀ᶠ z : Param A × ℝ in 𝓝 0, z.2 ≠ 0 →
    (form A).value (shrink z.1 z.2) =
      z.2 * ScalarModel.shift z.1 + z.2^2 * (form A).value (transfer z.1 z.2) := by
  let y := fun z : Param A × ℝ => (form A).c (transfer z.1 z.2)
  have hy : Tendsto y (𝓝 0) (𝓝 0) := by
    have h := (form A).crit.reg.continuousAt.tendsto
    rw [(form A).crit.zero] at h
    exact h.comp transfer_loc
  have ht : Tendsto (fun z => (z,y z)) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds hy
  filter_upwards [ht.eventually function_eq,ht.eventually derivative_eq,
    (outer_loc.comp ht).eventually (form A).crit.unique,
    transfer_loc.eventually (form A).crit.critical] with z he hd hu hc hn
  have h₁ : dx f (outer (z,y z)) = 0 := by
    change dx f (outer (z,y z)) * z.2 = z.2^2 * dx f (transfer z.1 z.2,y z) at hd
    rw [show dx f (transfer z.1 z.2,y z) = 0 from hc,mul_zero] at hd
    exact (mul_eq_zero.mp hd).resolve_right hn
  have h₂ : (form A).c (shrink z.1 z.2) = z.2 * y z := hu h₁
  rw [Morse.value,Germ.minimum,h₂]
  exact he


end Corner.Dilation
