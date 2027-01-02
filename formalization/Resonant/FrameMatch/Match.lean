module
public import Resonant.FrameMatch.Superpose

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

def rotate (e : Fin k → Packet r₀) (d x : Fin k → E k) :=
  fun j => packetSum e (change d (x j))

def onFrame (e : Fin k → Field N) (d x : Fin k → E k) :=
  fun j => synth e (change d (x j))

structure Basis (v : Normal) (M : Fin r₀ → Cylinder) (h : ℝ) (I : Set ℝ)
    (l : Fin k → ℝ) (e : Fin k → Packet r₀) : Prop where
  frame : MFrame v M h I e
  modes : ∀ j, l j ∈ I ∧ MMode v M h (l j) (e j)

structure Lift (B : Base N) (D : Set (E N)) (P₀ : Feet N r₀)
    (M : Fin r₀ → Cylinder) (h : ℝ) (e : Fin k → Packet r₀)
    (g : Fin k → Field N) (v : Fin k → X B) : Prop where
  fields : ∀ j, CutoffLift B.d D P₀ M h (e j) (g j)
  rep : ∀ j, Reduce.Realizes B (g j) ((scale N h)⁻¹ • v j)

lemma Basis.rotate (P : Packets.System ν₀ 𝓜 h) (H : Basis ν₀ 𝓜 h I l 𝓔)
    (hd : Orthonormal ℝ d) (hx : Orthonormal ℝ x') :
    MFrame ν₀ 𝓜 h I (FrameMatch.rotate 𝓔 d x') :=
  AlmostFrame.rotated P.S H.frame (rotation hd hx)

lemma Basis.lift {v : Fin k → X B} (H : Basis ν₀ 𝓜 h I l 𝓔)
    (hg : Lift B D P₀ 𝓜 h 𝓔 e v) (d x : Fin k → E k) (j : Fin k) :
    CutoffLift B.d D P₀ 𝓜 h (FrameMatch.rotate 𝓔 d x j) (onFrame e d x j) :=
  synth_lift H.frame.2.1 hg.fields _

lemma Lift.rep_sum {v : Fin k → X B} (H : Lift B D P₀ 𝓜 h 𝓔 e v) (ξ : E k) :
    Reduce.Realizes B (synth e ξ) ((scale N h)⁻¹ • ∑ j, ξ j • v j) := by
  intro z
  simp only [synth,fun j => H.rep j z,ContinuousMap.smul_apply,ContinuousMap.sum_apply,
    smul_eq_mul,Finset.mul_sum,mul_left_comm]

lemma Lift.diff {v : Fin k → X B} {f : Fin k → Field N}
    (H : Lift B D P₀ 𝓜 h 𝓔 e v) (hd : Orthonormal ℝ d) (hx : Coordinates β U h f T M x')
    (j : Fin k) : Reduce.Realizes B (onFrame e d x' j - f j)
      ((scale N h)⁻¹ • ∑ q, change d (x' j) q • (v q - T (d q))) := by
  have ht : ∑ q, change d (x' j) q • T (d q) = T (x' j) := by
    conv_rhs => rw [← recover hd (x' j),map_sum]
    simp only [map_smul]
  simp only [smul_sub,Finset.sum_sub_distrib,ht]
  exact (H.rep_sum _).sub (hx.rep j)

end Corner.FrameMatch
