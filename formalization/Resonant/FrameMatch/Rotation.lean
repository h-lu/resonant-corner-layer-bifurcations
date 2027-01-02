module
public import Resonant.DirectTransfer.Arbitrary

@[expose] public noncomputable section
namespace Corner.FrameMatch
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
open BandTransfer ReverseTransfer LogBounds DirectTransfer
variable {l₀ : ι → Fin k → ℝ} {f₀ : ι → Fin k → Field N}
    {v₀ p₀ : ι → Fin k → X B} {ℓ : ι → ℝ}
    {F₀ : ι → Frame B m} {M₀ : ι → MatrixR m} {Ξ₀ : ι → Fin k → E m}
variable {d x' : Fin k → E k} {d₀ x₀ : ι → Fin k → E k} {l : Fin k → ℝ}

def change (d : Fin k → E k) (ξ : E k) : E k :=
  WithLp.toLp 2 (fun j => ⟪d j,ξ⟫)

lemma change_apply (d : Fin k → E k) (ξ : E k) (j : Fin k) :
    change d ξ j = ⟪d j,ξ⟫ := rfl

lemma recover (hd : Orthonormal ℝ d) (ξ : E k) : ∑ j, change d ξ j • d j = ξ :=
  AlmostFrame.reconstruct hd _

lemma isometry (hd : Orthonormal ℝ d) (ξ η : E k) :
    ⟪change d ξ,change d η⟫ = ⟪ξ,η⟫ := by
  rw [AlmostFrame.dot]
  conv_rhs => rw [← recover hd ξ,sum_inner]
  simp only [real_inner_smul_left,change_apply]

lemma rotation (hd : Orthonormal ℝ d) (hx : Orthonormal ℝ x') :
    Orthonormal ℝ (fun j => change d (x' j)) :=
  orthonormal_iff_ite.mpr fun j q => (isometry hd _ _).trans (orthonormal_iff_ite.mp hx j q)

lemma matrix (hd : Orthonormal ℝ d) (M : MatrixR k) (l : Fin k → ℝ) (ξ η : E k) :
    ⟪ξ,M η⟫ - (∑ j, change d ξ j * (l j * change d η j)) =
      ⟪ξ,∑ j, change d η j • (M (d j) - l j • d j)⟫ := by
  conv_lhs => lhs; rw [← recover hd η,map_sum,inner_sum]
  rw [← Finset.sum_sub_distrib,inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,real_inner_smul_right,real_inner_smul_right,inner_sub_right,real_inner_smul_right,
    change_apply d ξ,real_inner_comm (d j) ξ]
  ring

lemma mass_cost (hd : ∀ᶠ i in R.l, Orthonormal ℝ (d₀ i)) (j : Fin k) :
    Cost R false (fun i => d₀ i j) :=
  constant_rate (S := 1) (hd.mono fun _ hi => (hi.norm_eq_one j).le)

lemma cost (hd : ∀ᶠ i in R.l, Orthonormal ℝ (d₀ i))
    (hx : ∀ᶠ i in R.l, Orthonormal ℝ (x₀ i)) (j : Fin k) :
    Cost R false (fun i => change (d₀ i) (x₀ i j)) :=
  mass_cost ((hd.and hx).mono fun _ h => rotation h.1 h.2) j

lemma entry_error (H : Fixed R l₀ v₀ T₀ D₀ d₀) (hx : ∀ᶠ i in R.l, Orthonormal ℝ (x₀ i))
    (j q : Fin k) :
    Cost R true (fun i => ⟪x₀ i j,D₀ i (x₀ i q)⟫ -
      (∑ r, change (d₀ i) (x₀ i j) r * (l₀ i r * change (d₀ i) (x₀ i q) r))) := by
  have hh := Cluster.sum_cost Finset.univ fun r => (H.block r).smul
    ((cost H.ortho hx q).clm (EuclideanSpace.proj r))
  refine (AlmostFrame.inner_cost hh (mass_cost hx j)).congr ?_
  filter_upwards [H.ortho] with i hi
  rw [matrix hi,real_inner_comm]
  rfl

end Corner.FrameMatch
