module
public import Resonant.WaveDecay.Schur

@[expose] public noncomputable section
namespace Corner.WaveFrame
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RayPath (State spatial Symbol)
variable {n m : ℕ} {x y p q v w : E n} {r t h C : ℝ} {z : State n} {A : Symbol n}
open PathCalc (Arc path primitive post)
open WavePhase (Phase Chord linear)
open Virial (divergence)
open Physical (standard)
variable {F : Phase A} {b : Chord n} {u : E n × E n} {k : ℕ} {θ : ℝ}
open WaveDecay (Region root error kernel envelope)
open Real (cos sin)
open scoped Real FourierTransform SchwartzMap
variable {f g : E n → ℝ} {K D : Set (E n)} {R : Region F r}

def power (K : Set (E n)) (f S : Field n) :=
  (∫ x in K, f x * cos (S x))^2 + (∫ x in K, f x * sin (S x))^2

def flat (K : Set (E n)) (h : ℝ) (f : Field n) (p : E n) := power K f (fun x => ⟪x,p⟫ / h)

def density (F : Phase A) (K : Set (E n)) (h : ℝ) (f : Field n) (p : E n) :=
  power K (fun x => f x * WaveDecay.root F (x,p)) (fun x => F.S (x,p)/h)

lemma flat_eq (hk : IsCompact K) (hf : ContinuousOn f K) (hs : ∀ x ∉ K, f x = 0)
    (hh : 0 < h) (p : E n) :
    flat K h f p =
      ‖𝓕 (fun x => (f x:ℂ)) ((2*π*h)⁻¹ • p)‖^2 := by
  let g (x : E n) := Complex.exp ((↑(-2 * π * ⟪x,(2*π*h)⁻¹ • p⟫) : ℂ) * Complex.I) • (f x:ℂ)
  have hi : IntegrableOn g K := by
    apply ContinuousOn.integrableOn_compact hk
    unfold g
    fun_prop
  have hc : ∀ x ∉ K, g x = 0 := fun x hx => by simp [g,hs x hx]
  have ht (x : E n) : -2*π*⟪x,(2*π*h)⁻¹ • p⟫ = -(⟪x,p⟫ / h) := by
    rw [real_inner_smul_right]
    field_simp
  have hr (x : E n) : (g x).re = f x * cos (⟪x,p⟫/h) := by
    unfold g
    rw [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re,ht,Real.cos_neg,mul_zero,sub_zero,mul_comm]
  have hm (x : E n) : (g x).im = -(f x * sin (⟪x,p⟫/h)) := by
    unfold g
    rw [smul_eq_mul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im,ht,Real.sin_neg,mul_zero,zero_add,neg_mul,mul_comm]
  have h₁ : (∫ x in K, (g x).re) = (∫ x in K, g x).re := integral_re hi
  have h₂ : (∫ x in K, (g x).im) = (∫ x in K, g x).im := integral_im hi
  rw [Real.fourier_eq',← setIntegral_eq_integral_of_forall_compl_eq_zero hc,
    Complex.sq_norm,Complex.normSq_apply,← h₁,← h₂]
  simp_rw [hr,hm,integral_neg]
  unfold flat power
  ring

end Corner.WaveFrame
