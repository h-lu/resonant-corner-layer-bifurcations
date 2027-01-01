module
public import Resonant.PacketTests.Products
public import Resonant.AngularMass.Limit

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

def tolerance (h : ℝ) := h ^ Rlog h

lemma small (R : Regime ι) : Cost R true (fun i => tolerance (R.h i)) := by
  intro K
  filter_upwards [R.scale,(Shear.large.comp R.down).eventually (eventually_ge_atTop K)]
    with i hi hj
  rw [tolerance,Real.norm_of_nonneg (Real.rpow_nonneg hi.1.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hj

def cut (J : ι → Finset ℤ) (V : ι → Fin r₀ → JetPull.Slot → ℝ) :=
  fun i => truncate (both (J i)) (V i)

def Good (R : Regime ι) (J : ι → Finset ℤ)
    (V W : ι → Fin r₀ → JetPull.Slot → ℝ) :=
  ∀ᶠ i in R.l, ‖packetPair (cut J V i) (cut J W i) - ChartMeasure.mass (V i) (W i)‖ ≤
    tolerance (R.h i)

lemma Good.error (h : Good R J₀ V₁ V₂) :
    Cost R true (fun i => packetPair (cut J₀ V₁ i) (cut J₀ V₂ i) - ChartMeasure.mass (V₁ i) (V₂ i)) :=
  Cost.of_le (small R) (h.mono fun _ hi => hi.trans (Real.le_norm_self _))

lemma choose (hv : ∀ j, ∀ᶠ i in R.l, ∀ q, PacketLift.Waveform (𝓜 q) (R.h i) (A₃ i j q))
    (hw : ∀ j, ∀ᶠ i in R.l, ∀ q, PacketLift.Waveform (𝓜 q) (R.h i) (A₄ i j q)) :
    ∃ J, (∀ j s, Good R J (fun i => A₃ i j) (fun i => A₃ i s)) ∧
      ∀ j, Good R J (fun i => A₄ i j) (fun i => A₄ i j) := by
  have hr (i) (hi : 0 < R.h i)
      (hf : ∀ j q, PacketLift.Waveform (𝓜 q) (R.h i) (A₃ i j q))
      (hg : ∀ j q, PacketLift.Waveform (𝓜 q) (R.h i) (A₄ i j q)) :=
    AngularMass.common hf hg (Real.rpow_pos_of_pos hi (Rlog (R.h i)))
  choose! J h₁ h₂ using hr
  have hs := R.pos.and ((eventually_all.mpr hv).and (eventually_all.mpr hw))
  exact ⟨J,fun j s => hs.mono fun i h => h₁ i h.1 h.2.1 h.2.2 j s,
    fun j => hs.mono fun i h => h₂ i h.1 h.2.1 h.2.2 j⟩

end Corner.ReverseWaves
