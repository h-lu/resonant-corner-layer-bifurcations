module
public import Resonant.FrameMatch.Rotation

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

lemma evaluate (he : ∀ j, RealPacket 𝓜 (𝓔 j)) (ξ : E k) (i : Fin r₀)
    (z x φ : ℝ) : evaluatePacket (packetSum 𝓔 ξ) i z x φ =
      ∑ j, ξ j * evaluatePacket (𝓔 j) i z x φ := by
  let f := fun (j : Fin k) (m : ℤ) => (ξ j : ℂ) * (phase (m*φ) * 𝓔 j i m z x)
  have hf (j : Fin k) : Summable (f j) :=
    Packets.summable_on ((he j) i).1 (fun m hm => by simp [f,hm])
  have hh (m : ℤ) : phase (m*φ) * packetSum 𝓔 ξ i m z x =
      ∑ j, f j m := by
    simp only [packetSum,Finset.sum_apply,Finset.mul_sum,Pi.smul_apply,
      Complex.real_smul,f,mul_left_comm]
  simp only [evaluatePacket,hh]
  rw [Summable.tsum_finsetSum (fun j _ => hf j),Complex.re_sum]
  simp [f,tsum_mul_left]

lemma synth_smooth (he : ∀ j, Smooth B.d.closed (e j)) (ξ : E k) :
    Smooth B.d.closed (synth e ξ) :=
  fun _ hx => ContDiffAt.sum fun j _ => contDiffAt_const.mul (he j _ hx)

lemma synth_lift (he : ∀ j, RealPacket 𝓜 (𝓔 j))
    (hg : ∀ j, CutoffLift B.d D P₀ 𝓜 h (𝓔 j) (e j)) (ξ : E k) :
    CutoffLift B.d D P₀ 𝓜 h (packetSum 𝓔 ξ) (synth e ξ) := by
  refine ⟨synth_smooth (fun j => (hg j).1) _,fun z hz => ?_,fun i x φ t ht => ?_⟩
  · simp [synth,fun j => (hg j).2.1 hz]
  · simp only [synth,evaluate he,fun j => (hg j).2.2 i x φ t ht,Finset.mul_sum,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring

end Corner.FrameMatch
