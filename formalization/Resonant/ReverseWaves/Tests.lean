module
public import Resonant.ReverseWaves.Selection

@[expose] public noncomputable section
namespace Corner.ReverseWaves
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
open Azimuthal (truncate both)
variable {V₁ V₂ : ι → Fin r₀ → JetPull.Slot → ℝ}
    {A₃ A₄ : ι → Fin k → Fin r₀ → JetPull.Slot → ℝ}
    {J₀ : ι → Finset ℤ}

structure Response (S : Meridian.Scale) (𝓜 : Fin r₀ → Cylinder) (h b : ℝ)
    (V W : Fin r₀ → JetPull.Slot → ℝ) : Prop where
  field : ∀ j, PacketLift.Waveform (𝓜 j) h (V j)
  residual : ∀ j, PacketLift.Waveform (𝓜 j) h (W j)
  eq : ∀ j, CylinderOp.full S (𝓜 j) h b (OrthogonalTube.cast (V j)) =
    OrthogonalTube.cast (W j)

lemma Good.transport (hg : Good R J₀ V₁ V₂)
    (hc : Approx R (fun i => ChartMeasure.mass (V₁ i) (V₂ i)) ℓ) :
    Approx R (fun i => packetPair (cut J₀ V₁ i) (cut J₀ V₂ i)) ℓ :=
  (show Approx R _ _ from ⟨hc.left,hg.error⟩).trans hc

theorem tests (H : PacketBounds.Control ν₀ 𝓜 S₁)
    (hv : ∀ j, ∀ᶠ i in R.l, Response S₁ 𝓜 (R.h i) (l₀ i j) (A₃ i j) (A₄ i j))
    (hm : ∀ j q, Approx R (fun i => ChartMeasure.mass (A₃ i j) (A₃ i q))
      (fun _ => if j = q then 1 else 0))
    (he : ∀ j, Cost R true (fun i => ChartMeasure.mass (A₄ i j) (A₄ i j))) :
    ∃ w y, ReverseTransfer.Tests R ν₀ 𝓜 l₀ w y := by
  obtain ⟨J,hf,hg⟩ := choose (fun j => (hv j).mono fun _ h => h.field)
    (fun j => (hv j).mono fun _ h => h.residual)
  refine ⟨fun i j => truncate (both (J i)) (A₃ i j),fun i j => truncate (both (J i)) (A₄ i j),
    ?_,fun j q => (hf j q).transport (hm j q),fun j => ((hg j).transport (Approx.zero (he j))).flat⟩
  filter_upwards [H.ranges R,eventually_all.mpr hv] with i hi hv' j
  exact Azimuthal.tests (fun q => (hi q).valid) H.scale (hv' j).field
    (hv' j).residual (hv' j).eq (J i)

end Corner.ReverseWaves
