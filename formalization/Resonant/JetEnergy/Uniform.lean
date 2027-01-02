module
public import Resonant.JetEnergy.Absorb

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

def input (P : Cluster.System B k) (ξ : E k) := P.frame ξ
def response (P : Cluster.System B k) (ξ : E k) := P.inv (input P ξ ^ 2)

structure Bounds (R : Regime ι) (P : ι → Cluster.System B k) (r : ι → ℝ) (ξ : ι → E k) : Prop where
  path : ∀ᶠ i in R.l, RealPath (P i) (r i) (ξ i)
  init : Cost R true (fun i => RayEnergy.waveJet (P i) (r i) (ξ i) 0)
  act : Cost R false (fun i => input (P i) (ξ i))
  inv : Cost R false (fun i => (P i).inv)
  error : Cost R true (fun i => (P i).error)

namespace Bounds

variable (H : Bounds R P₁ τ ξ₀)
include H

lemma first :
    Approx R (fun i => RayEnergy.waveJet (P₁ i) (τ i) (ξ₀ i) 1) (fun i => input (P₁ i) (ξ₀ i)) := by
  apply absorb H.inv H.init H.act
  filter_upwards [H.path] with i hi
  rw [← hi.first,hi.fixed,ite_eq_left rfl]
  rfl

lemma second :
    Approx R (fun i => RayEnergy.waveJet (P₁ i) (τ i) (ξ₀ i) 2)
      (fun i => (-2:ℝ) • response (P₁ i) (ξ₀ i)) := by
  have hf := H.first.square.smul 2
  have he := with_term (V := fun i => RayEnergy.waveJet (P₁ i) (τ i) (ξ₀ i) 2)
    H.inv H.init hf
  refine (he ?_).congr EventuallyEq.rfl ?_
  · filter_upwards [H.path] with i hi
    rw [← smul_add,← hi.second,hi.fixed,ite_eq_right (by decide)]
  · exact Eventually.of_forall fun i => by simp [response]

lemma third :
    Cost R false (fun i => RayEnergy.waveJet (P₁ i) (τ i) (ξ₀ i) 3) := by
  refine (with_term H.inv H.init ((H.first.mul H.second).smul 6) ?_).left
  filter_upwards [H.path] with i hi
  rw [← hi.third,hi.fixed,ite_eq_right (by decide)]

lemma kernel :
    Cost R false (fun i => response (P₁ i) (ξ₀ i)) :=
  apply_right H.inv H.first.square.right

end Bounds

end Corner.JetEnergy
