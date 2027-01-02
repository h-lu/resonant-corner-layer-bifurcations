module
public import Resonant.JetEnergy.Uniform

@[expose] public noncomputable section
namespace Corner.JetEnergy
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable {P₀ : Cluster.System B k} {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open RayEnergy

def leading (P : Cluster.System B k) (ξ : E k) : ℕ → X B
  | 2 => (2:ℝ) • (input P ξ ^ 2)
  | 3 => (-12:ℝ) • (input P ξ * response P ξ)
  | _ => 0

namespace Bounds

variable (H : Bounds R P₁ τ ξ₀)
include H

lemma source (hn : n ≤ 3) :
    Approx R (fun i => sourceJet (P₁ i) (τ i) (ξ₀ i) n)
      (fun i => leading (P₁ i) (ξ₀ i) n) := by
  have hf := Approx.zero H.init
  interval_cases n
  · apply Approx.zero
    apply (H.error.add (H.init.mul H.init.bounded)).congr
    exact Eventually.of_forall fun _ => by dsimp only; rw [RealPath.zero,sq]
  · apply Approx.zero
    apply ((H.init.mul H.first.left).smul (Cost.const R (2:ℝ))).congr
    exact H.path.mono fun _ h => h.first
  · refine ((H.first.square.add (hf.mul H.second)).smul 2).congr
      (H.path.mono fun _ h => h.second) ?_
    exact Eventually.of_forall fun _ => by simp [leading]
  · refine (((H.first.mul H.second).smul 6).add ((hf.mul (Approx.refl H.third)).smul 2)).congr
      (H.path.mono fun _ h => h.third) ?_
    exact Eventually.of_forall fun i => by
      simp only [leading,zero_mul,smul_zero,add_zero,mul_smul_comm,smul_smul]
      norm_num

end Bounds

end Corner.JetEnergy
