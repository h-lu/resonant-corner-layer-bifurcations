module
public import Resonant.SquareLift.Difference
public import Resonant.PacketTrial.Forward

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

def sample (B : Base N) (f : ι → Field N) (i : ι) := Away.trace B (f i)

def Lifted (R : Regime ι) (B : Base N) (D : Set (E N)) (P₀ : Feet N r₀)
    (M : Fin r₀ → Cylinder) (u : ι → Packet r₀) (f : ι → Field N) :=
  ∀ᶠ i in R.l, CutoffLift B.d D P₀ M (R.h i) (u i) (f i)

structure Matched (R : Regime ι) (B : Base N) (D : Set (E N)) (P₀ : Feet N r₀)
    (M : Fin r₀ → Cylinder) (u : ι → Packet r₀) (f : ι → Field N) : Prop where
  tame : Tame R M u
  smooth : ∀ᶠ i in R.l, Smooth B.d.closed (f i)
  close : ∃ g, Lifted R B D P₀ M u g ∧ Approx R (sample B f) (sample B g)

lemma trace_unique (h : Smooth B.d.closed f) (h' : Smooth B.d.closed g) (he : Same B.d f g) :
    Away.trace B f = Away.trace B g := by
  ext x
  rw [← Away.trace_eq B h x,← Away.trace_eq B h' x]
  exact he x.property

lemma Lifted.unique (hp : Pieces B.d D P₀) (hf : Lifted R B D P₀ 𝓜 U₁ g₁)
    (hg : Lifted R B D P₀ 𝓜 U₁ g₂) : sample B g₁ =ᶠ[R.l] sample B g₂ := by
  filter_upwards [hf,hg] with i hi hj
  exact trace_unique hi.1 hj.1 (PacketLift.cutoff_unique hi hj hp)

lemma Lifted.cost (A : PacketLift.Range ν₀ B.d D U P₀ 𝓜 β.field ε)
    (hu : Tame R 𝓜 U₁) (hf : Lifted R B D P₀ 𝓜 U₁ g₁) :
    Cost R false (sample B g₁) := by
  obtain ⟨f,hg⟩ := LiftError.obtain_lift A hu
  have h₁ := (LiftError.global A hu hg 0).cost (B := B) (u := sample B f)
    (hg.mono fun _ hi => Away.trace_eq B hi.cutoff.1)
  exact h₁.congr (hf.unique A.pieces (hg.mono fun _ hi => hi.cutoff))

lemma Lifted.matched (A : PacketLift.Range ν₀ B.d D U P₀ 𝓜 β.field ε)
    (hu : Tame R 𝓜 U₁) (hf : Lifted R B D P₀ 𝓜 U₁ g₁) :
    Matched R B D P₀ 𝓜 U₁ g₁ :=
  ⟨hu,hf.mono fun _ hi => hi.1,g₁,hf,Approx.refl (hf.cost A hu)⟩

lemma Matched.compare (H : Matched R B D P₀ 𝓜 U₁ g₁) (hp : Pieces B.d D P₀)
    (hg : Lifted R B D P₀ 𝓜 U₁ g₂) : Approx R (sample B g₁) (sample B g₂) := by
  obtain ⟨f,hf,he⟩ := H.close
  exact he.congr EventuallyEq.rfl (hg.unique hp hf)

end Corner.PacketTests
