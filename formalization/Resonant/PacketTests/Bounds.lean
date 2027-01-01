module
public import Resonant.PacketTests.Pair

@[expose] public noncomputable section
namespace Corner.PacketTests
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
variable {g₀ : ι → Fin k → Field N}

open PacketBounds FrameMatch
variable {S₁ : Meridian.Scale} {g₁ g₂ : ι → Field N} {U₁ U₂ : ι → Packet r₀}
    {u₁ u₂ : Packet r₀}
variable {g₃ g₄ : ι → Field N} {π₀ : ι → E k} {Y₁ : ι → Packet r₀}

lemma from_close (A : PacketLift.Range ν₀ B.d D U P₀ 𝓜 β.field ε)
    (hu : Tame R 𝓜 U₁) (hf : ∀ᶠ i in R.l, Smooth B.d.closed (g₁ i))
    (hg : Lifted R B D P₀ 𝓜 U₁ g₂)
    (hs : Spatial R true B.d 0 (fun i => g₂ i - g₁ i)) : Matched R B D P₀ 𝓜 U₁ g₁ := by
  refine ⟨hu,hf,g₂,hg,hg.cost A hu,?_⟩
  have hd : Cost R true (fun i => sample B g₂ i - sample B g₁ i) :=
    hs.cost ((hg.and hf).mono fun _ hi =>
      (Away.trace_eq B hi.1.1).sub (Away.trace_eq B hi.2))
  exact Cost.of_le hd (Eventually.of_forall fun _ => (norm_sub_rev _ _).le)

lemma coordinates (h : ∀ j, Cost R true (fun i => π₀ i j)) : Cost R true π₀ := by
  have he (j : Fin k) : Cost R true (fun i => π₀ i j • standard j) :=
    AlmostFrame.flat_smul (h j) (Cost.const R _)
  exact (Cluster.sum_cost (f := fun i j => π₀ i j • standard j) Finset.univ he).congr
    (Eventually.of_forall fun _ => (vector_sum _).symm)

lemma perp (A : PacketLift.Range ν₀ B.d D U P₀ 𝓜 β.field ε)
    (hc : PacketBounds.Control ν₀ 𝓜 S₁)
    (H : ∀ j, Matched R B D P₀ 𝓜 (fun i => e₀ i j) (fun i => f₀ i j))
    (G : Matched R B D P₀ 𝓜 U₂ g₂)
    (ho : ∀ᶠ i in R.l, MPerp (e₀ i) (U₂ i)) :
    Cost R true (fun i => coeffs B.d β.field (density N) (R.h i) (f₀ i) (g₂ i)) := by
  apply coordinates
  intro j
  apply ((H j).pair A hc G).congr
  filter_upwards [ho] with i hi
  rw [hi j,sub_zero]
  rfl

lemma sup (hf : ∀ᶠ i in R.l, Reduce.Realizes B (g₁ i) (V i))
    (hc : Cost R true V) (K : ℝ) :
    ∀ᶠ i in R.l, SupLE B.d (g₁ i) (R.h i ^ K) := by
  filter_upwards [hf,hc K] with i hi ht x hx
  rw [hi ⟨x,hx⟩,← Real.norm_eq_abs]
  exact ((V i).norm_coe_le_norm _).trans ht

end Corner.PacketTests
