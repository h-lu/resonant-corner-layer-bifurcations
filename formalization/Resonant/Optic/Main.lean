module
public import Resonant.Optic.Coefficient

@[expose] public noncomputable section
namespace Corner.Optic
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open SurfaceSpec (DataSet bounded)
open SurfaceSpec (μ)
variable {s : DataSet B 1 0 ρ}
  {R : Model (N-1) ≃ₗᵢ[ℝ] E N} {p₀ q₀ ξ₀ : E (N-1)} {x₀ : E N}
  {Φ : E (N-1) → E N} {Ψ : E N → E (N-1)} {U : E N →L[ℝ] E (N-1)}
open RefBuild (coord_zero)
variable {Z : Base B ρ x₀}
open RayPath (spatial Symbol)
open WavePhase (Phase)
variable {A : Symbol n} {F : Phase A} {z₀ p₁ : E n}
open PacketTrace (mode normSq coeff)
open PacketBand (principal)
open Real (cos sin)
open scoped Real
variable {Q : Chart B ρ x₀}
variable {W : Window Q f}

def target (B : Sheet N) (ρ f : Field N) :=
  omega (N-1) * ∫ y in B.D, f y^2 * ρ y ^ (((N-1:ℕ):ℝ)/2) ∂area N

namespace Window
variable (W : Window Q f) (s : DataSet B 1 0 ρ)

lemma mass (p : E (N-1)) :
    (W.bundle s).mass p = ∫ ξ in Q.K, f (Q.Z.Φ ξ)^2 * Q.F.det ((ξ,ξ),p) := by
  rw [BandLeak.Bundle.mass,normSq,W.pull _ (by
    intro y hy
    simp [bundle,Q.amp_zero p hy])]
  apply setIntegral_congr_fun Q.compact.measurableSet
  intro ξ hξ
  have hp := (Q.region.good _ hξ _ hξ p).2.2
  simp only [bundle,Chart.amp,Q.inv hξ,WaveDecay.root,div_pow,mul_pow,
    Q.factor_sq s hξ,Real.sq_sqrt hp.le]
  have hh := (Q.geometry _ hξ).pos
  have ht := s.weight _ (Q.geometry _ hξ).mem
  field_simp

lemma main : Integrable (W.bundle s).main ∧
    (∫ p, (W.bundle s).main p) = target B ρ f := by
  let D := closedBall (0:E (N-1)) 1
  let G (ξ p : E (N-1)) := f (Q.Z.Φ ξ)^2 * Q.F.det ((ξ,ξ),p)
  have hc : ContinuousOn (Function.uncurry G) (Q.K ×ˢ D) := by
    intro z hz
    have h := Q.geometry _ hz.1
    apply ContinuousAt.continuousWithinAt
    exact (((W.reg _ h.mem).continuousAt.comp (x := z.1) h.smooth.continuousAt).comp
      (x := z) continuousAt_fst |>.pow 2).mul
      (Q.F.det_reg.continuous.continuousAt.comp (x := z)
        ((continuousAt_fst.prodMk continuousAt_fst).prodMk continuousAt_snd))
  have hi : Integrable (Function.uncurry G)
      ((volume.restrict Q.K).prod (volume.restrict D)) := by
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact (Q.compact.prod (isCompact_closedBall ..))
  have he : (W.bundle s).mass = fun p => ∫ ξ in Q.K, G ξ p := funext (W.mass s)
  constructor
  · change Integrable (D.indicator (W.bundle s).mass)
    rw [he,integrable_indicator_iff measurableSet_closedBall]
    exact hi.integral_prod_right
  change (∫ p, D.indicator (W.bundle s).mass p) = _
  rw [integral_indicator measurableSet_closedBall,he,← integral_integral_swap (f := G) hi,
    target,W.pull _ (by
      intro y hy
      simp [image_eq_zero_of_notMem_tsupport hy]),← integral_const_mul]
  apply setIntegral_congr_fun Q.compact.measurableSet
  intro ξ hξ
  dsimp only [G,D]
  rw [integral_const_mul,Q.det_int s hξ]
  ring

end Window

end Corner.Optic
