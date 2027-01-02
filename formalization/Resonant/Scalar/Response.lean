module
public import Resonant.Scalar.Branch
public import Resonant.Scalar.Scale

@[expose] public noncomputable section
namespace Corner.ScalarModel
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
open Corner.Germ Quadratic
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]


variable {d M b x : ℝ} {T : A →L[ℝ] A} {v e : A} {l : A →L[ℝ] ℝ} {z : Arg A}

def inputSpec (z : Arg A) : Spec A := (z,branch z)
def slope (z : Arg A) := D (inputSpec z)
def tangentR (z : Arg A) := R (inputSpec z)

structure Valid (z : Arg A) : Prop where
  wave : W z = z.2 • vec z.1 + δ z.1^3 • Z z
  inv : (lin (inputSpec z)).IsInvertible
  eq : branch z = rhs (inputSpec z)

lemma valid : ∀ᶠ z in 𝓝 (0:Arg A), Valid z := by
  have ht : Tendsto (inputSpec (A := A)) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds (by simpa only [branch_zero] using branch_reg.continuousAt.tendsto (x := (0:Arg A)))
  filter_upwards [W_split,ht.eventually invertible,branch_eq] with z h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

lemma Valid.slope_eq (hz : Valid z) :
    slope z = vec z.1 + δ z.1^3 • op z.1
      ((κ z.1 * branch z) • slope z - (2:ℝ) • (W z * slope z)) := by
  have h := D_split hz.inv
  rw [R_eq] at h
  exact h

lemma Valid.product (hz : Valid z) :
    W z * slope z = z.2 • vec z.1 ^ 2 +
      δ z.1^3 • (Z z * slope z + z.2 • (vec z.1 * tangentR z)) := by
  have h : slope z = vec z.1 + δ z.1^3 • tangentR z := D_split hz.inv
  rw [hz.wave,add_mul,smul_mul_assoc,smul_mul_assoc]
  conv_lhs => lhs; rw [h,mul_add,mul_smul_comm]
  rw [sq]
  module

def direction (z : Arg A) := (δ z.1)⁻¹ • slope z
def physical (z : Arg A) := κ z.1 * δ z.1^4 * branch z

lemma direction_eq (hd : d ≠ 0) (hz : Valid (args d M b T v e l x)) :
    let z := args d M b T v e l x
    direction z = v + T (physical z • direction z -
      (2:ℝ) • (answer (d^4) T (x • v - T e) * direction z)) := by
  let z := args d M b T v e l x
  have he : slope z = d • v + d^3 • (d • T)
      ((d*M*branch z) • slope z - (2:ℝ) • (W z * slope z)) := hz.slope_eq
  rw [smul_apply] at he
  dsimp only
  rw [← answer_args (M := M) (b := b) (l := l) hd]
  change d⁻¹ • slope z = v + T ((d*M*d^4*branch z) • d⁻¹ • slope z -
    (2:ℝ) • ((d^4 • W z) * (d⁻¹ • slope z)))
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul (d^4),
    show d*M*d^4*branch z*d⁻¹ = d^3*(d*M*branch z) by field_simp,
    show d^4*d⁻¹ = d^3 by field_simp,← smul_smul,smul_comm (2:ℝ),
    ← smul_sub,map_smul]
  apply smul_right_injective _ hd
  dsimp only
  rw [smul_inv_smul₀ hd,smul_add,smul_comm d (d^3)]
  exact he


lemma physical_eq (d M b : ℝ) (T : A →L[ℝ] A) (v e : A) (l : A →L[ℝ] ℝ) (x : ℝ) :
    physical (args d M b T v e l x) = M*d^5 * branch (args d M b T v e l x) := by
  change d*M*d^4 * branch _ = _
  ring

lemma spectral_eq (hd : d ≠ 0) (hM : M ≠ 0) (hl : l (v^2) = M)
    (hz : Valid (args d M b T v e l x)) :
    let z := args d M b T v e l x
    M*d^5*branch z = b + 2*l (answer (d^4) T (x • v - T e) * direction z) := by
  let z := args d M b T v e l x
  let J := Z z * slope z + z.2 • (vec z.1 * tangentR z)
  have he : branch z = b/(M*d^5) + 2*(x/d^5) + 2*((d/M) • l) J := hz.eq
  have hp : W z * slope z = (x/d^5) • (d • v)^2 + d^3 • J := hz.product
  dsimp only
  rw [← answer_args (M := M) (b := b) (l := l) hd]
  change M*d^5*branch z = b + 2*l ((d^4 • W z) * (d⁻¹ • slope z))
  rw [he,smul_apply,smul_eq_mul,smul_mul_assoc,mul_smul_comm,hp,smul_pow]
  simp only [map_smul,map_add,smul_eq_mul,hl]
  field_simp
  ring

end Corner.ScalarModel
