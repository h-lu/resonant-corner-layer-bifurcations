module
public import Resonant.PacketTests.Bounds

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

def rhs (β : Field N) (e : Fin k → Field N) (ξ η : E k) : Field N :=
  product β (synth e ξ) - synth e η

lemma discrepancy (β : Weight B) (hf : Smooth B.d.closed f)
    (he : ∀ j, Smooth B.d.closed (e j))
    (hr : Smooth B.d.closed (LiftError.error B.d U β.field h 0 g f)) (ξ η : E k) :
    Reduce.Realizes B (FieldEnergy.discrepancy B U β h e ξ η g)
      (β.density * (Away.trace B (LiftError.error B.d U β.field h 0 g f) -
        (Away.trace B (rhs β.field e ξ η) - Away.trace B f))) := by
  have hh : Smooth B.d.closed (rhs β.field e ξ η) := fun _ hx =>
    (product_smooth β (FrameMatch.synth_smooth he ξ) _ hx).sub (FrameMatch.synth_smooth he η _ hx)
  intro x
  rw [ContinuousMap.mul_apply,β.den,ContinuousMap.sub_apply,ContinuousMap.sub_apply,
    ← Away.trace_eq B hr x,← Away.trace_eq B hh x,← Away.trace_eq B hf x,
    LiftError.error,rhs,Pi.sub_apply,product,Tphys,FieldEnergy.discrepancy]
  have hp := (β.pos _ x.property).ne'
  field_simp
  ring

lemma residual (A : PacketLift.Range ν₀ B.d D U P₀ 𝓜 β.field ε)
    (hc : PacketBounds.Control ν₀ 𝓜 S₁)
    (he : ∀ᶠ i in R.l, ∀ j, Smooth B.d.closed (f₀ i j))
    {η₀ : ι → E k}
    (H : Matched R B D P₀ 𝓜 U₁ (fun i => rhs β.field (f₀ i) (π₀ i) (η₀ i)))
    (hv : Tame R 𝓜 U₂)
    (hg : ∀ᶠ i in R.l, PacketLift.Raised B.d D P₀ 𝓜 ε (R.h i) (U₂ i) (g₂ i))
    (hp : ∀ᶠ i in R.l, PacketGap.Residual ν₀ 𝓜 (R.h i) 0 (U₂ i) (U₁ i)) (K : ℝ) :
    ∀ᶠ i in R.l, SupLE B.d (FieldEnergy.discrepancy B U β (R.h i) (f₀ i) (π₀ i) (η₀ i)
      (g₂ i)) (R.h i ^ K) := by
  obtain ⟨f,hf⟩ := LiftError.obtain_lift A H.tame
  have ht := H.compare A.pieces (g₂ := f) (hf.mono fun _ hi => hi.cutoff)
  obtain ⟨hs,he'⟩ := LiftError.global_error A hc.scale hv H.tame (Cost.zero R false) hg hf hp 0
  have hw := he'.cost (B := B) (u := fun i => Away.trace B
    (LiftError.error B.d U β.field (R.h i) 0 (g₂ i) (f i))) (hs.mono fun _ hi => Away.trace_eq B hi)
  refine sup ?_ ((hw.sub ht.diff).mul_left (Cost.const R β.density)) K
  filter_upwards [he,hf,hs] with i hi hj hk
  exact discrepancy β hj.cutoff.1 hi hk _ _

end Corner.PacketTests
