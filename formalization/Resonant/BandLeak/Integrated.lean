module
public import Resonant.BandLeak.Radial

@[expose] public noncomputable section
namespace Corner.BandLeak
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
open PacketTrace (coeff normSq mode)
open PacketBand (osc principal Amp Phase Regular Divide packet Separates)
variable {J : Set (E N)} {K : Set (E m)} {ξ₀ η₀ : E m}
  {amp S : E m × E N → ℝ} {den : PacketBand.Args (E m) N → ℝ}
variable {L : Bundle B ρ m}

theorem Bundle.integrated (L : Bundle B ρ m) (A : SurfaceSpec.Expansion s)
    (hm : 0 < m) : ∃ C > 0, ∀ h ∈ Ioc (0:ℝ) 1, Integrable (L.trace A h) →
    Integrable L.main → |(∫ p, L.trace A h p) - ∫ p, L.main p| ≤ C*h := by
  obtain ⟨C,hC,h₁⟩ := L.pointwise A
  obtain ⟨D,hD,h₂⟩ := profile_bound hm
  refine ⟨C*D,by positivity,fun h hh ht hi => ?_⟩
  obtain ⟨hp,hq⟩ := h₂ h hh.1
  rw [← integral_sub ht hi]
  refine abs_integral_le_integral_abs.trans ((integral_mono (ht.sub hi).abs
    (hp.const_mul C) (fun p => h₁ _ hh p)).trans ?_)
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hq hC.le

end Corner.BandLeak
