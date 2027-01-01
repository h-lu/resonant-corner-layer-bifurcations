module
public import Resonant.Optic.Packet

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

namespace Window
variable (W : Window Q f) (P : SurfaceSpec.Expansion s)

lemma coefficient (p : E (N-1)) (h θ : ℝ) (i : ℕ) :
    coeff P i ((W.bundle s).wave p h θ) =
      ∫ ξ in Q.K, Q.weight f (mode P i) ξ * WaveDecay.root Q.F (ξ,p) *
        cos (Q.F.S (ξ,p)/h+θ) := by
  rw [coeff,W.pull _ (by
    intro y hy
    simp [BandLeak.Bundle.wave,PacketBand.test,bundle,Q.amp_zero p hy])]
  apply setIntegral_congr_fun Q.compact.measurableSet
  intro ξ hξ
  simp only [BandLeak.Bundle.wave,PacketBand.test,PacketBand.osc,bundle,
    Chart.amp,Chart.phase,Q.inv hξ,Q.weight_eq hξ]
  have hu := (Q.factor_pos s hξ).ne'
  field_simp
  rw [Q.factor_sq s hξ]
  ring

lemma intensity (h : ℝ) (i : ℕ) :
    (fun p => (W.bundle s).intensity P h p i) =
      WaveFrame.density Q.F Q.K h (Q.weight f (mode P i)) := by
  ext p
  simp only [BandLeak.Bundle.intensity,W.coefficient,add_zero,← sub_eq_add_neg,
    Real.cos_sub_pi_div_two,WaveFrame.density,WaveFrame.power]

lemma frame :
    ∃ C > 0, ∀ h > 0, ∀ i, Integrable (fun p => (W.bundle s).intensity P h p i) ∧
      |(∫ p, (W.bundle s).intensity P h p i) -
        (2*π*h)^(N-1) * normSq B ρ (f * mode P i)| ≤
      C*h*((2*π*h)^(N-1) * normSq B ρ (f * mode P i)) := by
  obtain ⟨C,hC,hb⟩ := WaveFrame.bound Q.region
  refine ⟨C,hC,fun h hh i => ?_⟩
  have he := hb h hh Q.K Subset.rfl Q.compact _ (W.weight_reg s (PacketTrace.smooth P i))
    (Q.weight_zero _ _)
  rw [W.weight_norm s,← W.intensity P] at he
  exact he

end Window

end Corner.Optic
