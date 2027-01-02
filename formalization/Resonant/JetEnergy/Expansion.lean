module
public import Resonant.JetEnergy.Series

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

structure FamilyBounds (R : Regime ι) (β : Weight B) (U : Family N) (c : Line)
    (S : ι → Set ℝ) (A : ι → ChartData B k) : Prop where
  present : ∀ᶠ i in R.l, Present β U c (R.h i) (S i) (A i)
  zero : Cost R true (fun i => ((A i).sys 0).wR (A i).scale 0)
  frame : Cost R false (fun i => ((A i).sys 0).frame)
  inv : Cost R false (fun i => ((A i).sys 0).inv)
  error : Cost R true (fun i => ((A i).sys 0).error)
  weight : Cost R false (fun i => c (R.h i))

lemma divide {f : ι → ℝ} (hf : Cost R true f) (b : ℝ) : Cost R true (fun i => f i / b) :=
  (hf.mul (Cost.const R b⁻¹)).congr (Eventually.of_forall fun _ => div_eq_mul_inv ..)

namespace FamilyBounds

variable (H : FamilyBounds R β U c S₀ A₁)
include H

lemma along (hξ : Cost R false ξ₀) :
    Bounds R (fun i => (A₁ i).sys 0) (fun i => (A₁ i).scale) ξ₀ := by
  refine ⟨H.present.mono (fun _ h => h.near _),H.zero.congr ?_,apply_right H.frame hξ,
    H.inv,H.error⟩
  exact Eventually.of_forall fun _ => by simp [RayEnergy.waveJet,RayEnergy.path]

theorem expansion (hξ : Cost R false ξ₀) (hn : n ≤ 4) :
    Cost R true (fun i =>
      physicalCoeff B.d U β.field c (R.h i) (A₁ i).chart (ξ₀ i) n -
        coeff ((A₁ i).sys 0) (c (R.h i)) (ξ₀ i) n) := by
  have hf := H.along hξ
  cases n with
  | zero =>
    have e₁ := divide (bil_cost (pair B) H.error.bounded hf.init) 2
    have e₂ := divide (bil_cost (pair B) (Approx.refl hf.init.bounded).square.right hf.init) 6
    apply ((e₁.sub e₂).mul_left H.weight).congr
    filter_upwards [H.present] with i hi
    simp [hi.origin,coeff]
  | succ n =>
    have e₁ := bil_cost (pair B) hf.act (hf.source (n := n) (by omega)).diff
    apply (divide (e₁.mul_left H.weight) (n+1).factorial).congr
    exact H.present.mono fun _ hi => hi.difference _ (by omega)

end FamilyBounds

end Corner.JetEnergy
