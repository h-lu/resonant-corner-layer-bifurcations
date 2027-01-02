module
public import Resonant.PacketTrace.Modes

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

def size (B : Sheet N) (ρ : Field N) := Real.sqrt (∫ y in B.D, ρ y ∂area N)

lemma bessel_sup (A : SurfaceSpec.Expansion s) (hf : Smooth B.D f)
    (hb : ∀ y ∈ B.D, |f y| ≤ C) (I : Finset ℕ) :
    ∑ i ∈ I, (coeff A i f)^2 ≤ (size B ρ*C)^2 := by
  refine (bessel A hf I).trans ?_
  have hp : 0 ≤ (∫ y in B.D, ρ y ∂area N) :=
    setIntegral_nonneg B.measurable fun _ hy => (s.weight _ hy).le
  rw [mul_pow,size,Real.sq_sqrt hp,← integral_mul_const]
  refine setIntegral_mono_on
    (Surface.integral B.hd B.label (s.hw.mul ((Surface.c2 hf).cont.pow _)))
    (Surface.integral B.hd B.label (s.hw.mul continuousOn_const)) B.measurable ?_
  intro y hy
  exact mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr ((hb y hy).trans (le_abs_self _))) (s.weight y hy).le

lemma add (A : SurfaceSpec.Expansion s) (i : ℕ)
    (hf : ContinuousOn f B.D) (hg : ContinuousOn g B.D) :
    coeff A i (f + g) = coeff A i f + coeff A i g := by
  simp only [coeff,Pi.add_apply,mul_add,add_mul]
  exact integral_add (Surface.integral B.hd B.label ((s.hw.mul hf).mul (cont A i)))
    (Surface.integral B.hd B.label ((s.hw.mul hg).mul (cont A i)))

lemma sub (A : SurfaceSpec.Expansion s) (i : ℕ)
    (hf : ContinuousOn f B.D) (hg : ContinuousOn g B.D) :
    coeff A i (f - g) = coeff A i f - coeff A i g := by
  simp only [coeff,Pi.sub_apply,mul_sub,sub_mul]
  exact integral_sub (Surface.integral B.hd B.label ((s.hw.mul hf).mul (cont A i)))
    (Surface.integral B.hd B.label ((s.hw.mul hg).mul (cont A i)))

lemma smul (A : SurfaceSpec.Expansion s) (i : ℕ) (c : ℝ) (f : Field N) :
    coeff A i (c • f) = c * coeff A i f := by
  rw [coeff,coeff,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

end Corner.PacketTrace
