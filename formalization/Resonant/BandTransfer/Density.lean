module
public import Resonant.Coverage.Choose

@[expose] public noncomputable section
namespace Corner.BandTransfer
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open RayEnergy
open JetEnergy
variable {r₀ : ℕ} {𝓜 : Fin r₀ → Cylinder} {𝓔 : Fin k → Packet r₀} {ν₀ : Normal}
open Crossing Up
open StaticFrames Coverage
variable {D : Set (E N)} {P₀ : Feet N r₀} {α θ : ι → ℝ} {e₀ : ι → Fin k → Packet r₀} {b₀ : ι → Fin k → Field N} {S : ℝ}

def small : Regime ℝ := ⟨𝓝[>] 0,id,tendsto_id⟩

lemma polynomial {f : Line}
    (hf : ∀ i : ℕ, Cost small false (logD i f)) : PolynomialLog f := by
  intro i
  simpa only [Real.norm_eq_abs,small,id_eq] using Variation.Growth.finish (hf i) small.scale

lemma density_pos (N : ℕ) (hh : 0 < h) : 0 < density N h := by
  have hper := Meridian.positive
  unfold density
  positivity

lemma multiplier (β : Weight B) : Multiplier B.d β.field (density N) := by
  have hp : 0 < period := Meridian.positive
  refine ⟨β.smooth,β.pos,?_,polynomial (fun i => ?_),polynomial (fun i => ?_)⟩
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have ht : 0 < h := hh
    exact ⟨density_pos N ht,contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id)
      (mul_ne_zero (pow_ne_zero _ hp.ne') ht.ne')⟩
  · have hc := (RankOne.inv_power small 1).mul
      (Cost.const small (iteratedDeriv i (fun t => density N (Real.exp t)) 0))
    apply hc.congr
    apply Eventually.of_forall
    intro h
    have he : (fun t => density N (h * Real.exp t)) =
        (fun t => h⁻¹ * density N (Real.exp t)) := by
      funext t
      simp only [density,one_div,mul_inv_rev]
      ring
    dsimp only [small,id,logD]
    rw [he,iteratedDeriv_const_mul_field,Real.rpow_one]
  · have hc := (Cost.h small).mul
      (Cost.const small (iteratedDeriv i (fun t => (density N (Real.exp t))⁻¹) 0))
    apply hc.congr
    apply Eventually.of_forall
    intro h
    have he : (fun t => (density N (h * Real.exp t))⁻¹) =
        (fun t => h * (density N (Real.exp t))⁻¹) := by
      funext t
      simp only [density,one_div,inv_inv]
      ring
    dsimp only [small,id,logD]
    rw [he,iteratedDeriv_const_mul_field]

end Corner.BandTransfer
