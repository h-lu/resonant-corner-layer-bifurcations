module
public import Resonant.PacketTests.Linear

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

def product (β f : Field N) : Field N := fun x => β x ^ 2 * (f x)^2

lemma product_smooth (β : Weight B) (hf : Smooth B.d.closed f) :
    Smooth B.d.closed (product β.field f) :=
  fun x hx => ((β.smooth x hx).pow 2).mul ((hf x hx).pow 2)

lemma trace_product (β : Weight B) (hf : Smooth B.d.closed f) :
    Away.trace B (product β.field f) = β.square * (Away.trace B f)^2 := by
  ext x
  rw [← Away.trace_eq B (product_smooth β hf) x,ContinuousMap.mul_apply,β.sq_apply,
    ContinuousMap.pow_apply,← Away.trace_eq B hf x]
  rfl

lemma power (β : Weight B) (hf : ∀ᶠ i in R.l, Smooth B.d.closed (g₁ i))
    (hg : ∀ᶠ i in R.l, Smooth B.d.closed (g₂ i)) (hc : Approx R (sample B g₁) (sample B g₂)) :
    Approx R (sample B (fun i => product β.field (g₁ i))) (sample B (fun i => product β.field (g₂ i))) :=
  ((Approx.refl (Cost.const R β.square)).mul hc.square).congr
    (hf.mono fun _ h => trace_product β h) (hg.mono fun _ h => trace_product β h)

lemma Matched.square (A : PacketLift.Range ν₀ B.d D U P₀ 𝓜 β.field ε)
    (hc : PacketBounds.Control ν₀ 𝓜 S₁) (H : Matched R B D P₀ 𝓜 U₁ g₁) :
    Matched R B D P₀ 𝓜 (SquareLift.squares R 𝓜 U₁) (fun i => product β.field (g₁ i)) := by
  have hv := hc.square H.tame
  obtain ⟨f,hf⟩ := LiftError.obtain_lift A H.tame
  obtain ⟨g,hg⟩ := LiftError.obtain_lift A hv
  have hf' : Lifted R B D P₀ 𝓜 U₁ f := hf.mono fun _ hi => hi.cutoff
  have hg' : Lifted R B D P₀ 𝓜 (SquareLift.squares R 𝓜 U₁) g := hg.mono fun _ hi => hi.cutoff
  have ht := power β H.smooth (hf'.mono fun _ hi => hi.1) (H.compare A.pieces hf')
  refine ⟨hv,H.smooth.mono fun _ hi => product_smooth β hi,g,hg',ht.trans (Approx.symm ⟨ht.right,?_⟩)⟩
  apply (SquareLift.spatial A hv hf hg 0).cost
  filter_upwards [hf',hg'] with i hi hj
  exact (Away.trace_eq B hj.1).sub (Away.trace_eq B (product_smooth β hi.1))

end Corner.PacketTests
