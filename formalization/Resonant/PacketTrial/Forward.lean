module
public import Resonant.PacketTrial.Mode

@[expose] public noncomputable section
namespace Corner.PacketTrial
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

theorem forward (A : TubeChart.Assembly ν₀ B.d D U P₀ 𝓜 β.field) (hS : 0 ≤ S) :
    FrameMatch.Forward β U ν₀ D P₀ 𝓜 S := by
  obtain ⟨ε,H⟩ := PacketLift.choose_width A
  obtain ⟨S₁,hc⟩ := A.control
  intro ι R k l I e he hl
  have hm (j : Fin k) := he.mono fun _ h => (h.modes j).2
  have hb (j : Fin k) := hl.mono fun _ h => h j
  have hu (j : Fin k) := hc.mode (hm j) hS (hb j)
  choose g hg using fun j => LiftError.obtain_lift H (hu j)
  let F (j : Fin k) (i : ι) :=
    LiftError.error B.d U β.field (R.h i) (l i j) (g j i) 0
  have ht (j : Fin k) := residual H hc (hu j) (cost R (hb j)) (hm j) (hg j)
  refine ⟨fun i j => g j i,fun i j => lift B (R.h i) (g j i),fun i j => lift B (R.h i) (F j i),
    ⟨?_,?_,fun j => (ht j).2⟩,?_⟩
  · exact (he.and (eventually_all.mpr fun j => (ht j).1)).mono
      fun _ h j => ⟨(h.1.modes j).1,h.2 j⟩
  · intro j q
    exact mass H hc (hu j) (hu q) (hg j) (hg q) (he.mono fun _ h => h.frame.2.2.1 j q)
  · filter_upwards [R.pos,eventually_all.mpr hg] with i hi h
    exact ⟨fun j => (h j).cutoff,fun j => represents hi (h j).cutoff.1⟩

end Corner.PacketTrial
