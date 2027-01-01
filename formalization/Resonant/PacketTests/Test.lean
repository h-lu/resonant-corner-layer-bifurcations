module
public import Resonant.PacketTests.Residual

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

theorem test (A : PacketLift.Range ν₀ B.d D U P₀ 𝓜 β.field ε)
    (hc : PacketBounds.Control ν₀ 𝓜 S₁)
    (H : ∀ j, Matched R B D P₀ 𝓜 (fun i => e₀ i j) (fun i => f₀ i j))
    (he : ∀ᶠ i in R.l, MFrame ν₀ 𝓜 (R.h i) (S₀ i) (e₀ i))
    (hg : ∀ᶠ i in R.l, PacketBounds.Gap ν₀ 𝓜 (R.h i) t (S₀ i))
    (hx : ∀ j, Cost R false (fun i => π₀ i j)) (K : ℝ) :
    ∀ᶠ i in R.l, FieldEnergy.Test ν₀ B U β (density N) 𝓜 (R.h i)
      (f₀ i) (e₀ i) (π₀ i) (R.h i ^ K) := by
  have hm := fun j => (H j).tame
  have hu := Matched.combine H hx
  obtain ⟨hF,V,hv,hY⟩ := hc.inverse he hg hm hx
  obtain ⟨g,hg'⟩ := LiftError.obtain_lift A hv
  have hl : Lifted R B D P₀ 𝓜 V g := hg'.mono fun _ h => h.cutoff
  have hv' := hl.matched A hv
  have hn := perp A hc H hv' (hY.mono fun _ h => h.1.2.1)
  have hη := Matched.combine H (Tame.coords hm hF S₁)
  have hp := (hu.square A hc).sub hη
  have hs := residual A hc (eventually_all.mpr fun j => (H j).smooth)
    hp hv hg' (hY.mono fun _ h => h.2) K
  filter_upwards [hu.cubic A hc hu K,hY,hg',hn K,hs,hu.cubic A hc hv' K]
    with i h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨(Real.norm_eq_abs _).symm.le.trans h₁,V i,g i,Packets.coords (e₀ i)
    (PacketBounds.source 𝓜 (R.h i) (e₀ i) (π₀ i)),h₂.1,h₃.classical A,h₄,h₅,
    (Real.norm_eq_abs _).symm.le.trans h₆⟩

end Corner.PacketTests
