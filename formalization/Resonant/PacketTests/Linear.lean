module
public import Resonant.PacketTests.Fields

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

lemma sub_trace (hf : Smooth B.d.closed f) (hg : Smooth B.d.closed g) :
    Away.trace B (f - g) = Away.trace B f - Away.trace B g := by
  have hs : Smooth B.d.closed (f - g) := fun x hx => (hf _ hx).sub (hg _ hx)
  ext x
  rw [← Away.trace_eq B hs x,Pi.sub_apply,ContinuousMap.sub_apply,
    Away.trace_eq B hf x,Away.trace_eq B hg x]

lemma Matched.sub (H : Matched R B D P₀ 𝓜 U₁ g₁) (G : Matched R B D P₀ 𝓜 U₂ g₂) :
    Matched R B D P₀ 𝓜 (fun i => U₁ i - U₂ i) (fun i => g₁ i - g₂ i) := by
  obtain ⟨f,hf,h₁⟩ := H.close
  obtain ⟨g,hg,h₂⟩ := G.close
  refine ⟨H.tame.sub G.tame,(H.smooth.and G.smooth).mono fun _ hi x hx =>
    (hi.1 x hx).sub (hi.2 x hx),fun i => f i - g i,?_,(h₁.sub h₂).congr ?_ ?_⟩
  · filter_upwards [H.tame.real,G.tame.real,hf,hg] with i h₁ h₂ h₃ h₄
    exact SquareLift.sub_cutoff h₁ h₂ h₃ h₄
  · exact (H.smooth.and G.smooth).mono fun _ hi => sub_trace hi.1 hi.2
  · exact (hf.and hg).mono fun _ hi => sub_trace hi.1.1 hi.2.1

lemma frame_trace (he : ∀ j, Smooth B.d.closed (e j)) (ξ : E k) :
    Away.trace B (synth e ξ) = ∑ j, ξ j • Away.trace B (e j) := by
  ext x
  rw [← Away.trace_eq B (FrameMatch.synth_smooth he ξ) x]
  simp only [synth,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    fun j => Away.trace_eq B (he j) x]

lemma Matched.combine (H : ∀ j, Matched R B D P₀ 𝓜 (fun i => e₀ i j) (fun i => f₀ i j))
    (hp : ∀ j, Cost R false (fun i => π₀ i j)) :
    Matched R B D P₀ 𝓜 (fun i => packetSum (e₀ i) (π₀ i)) (fun i => synth (f₀ i) (π₀ i)) := by
  choose g hg hh using fun j => (H j).close
  have hr := eventually_all.mpr fun j => (H j).tame.real
  have hs := eventually_all.mpr fun j => (H j).smooth
  have hl := eventually_all.mpr hg
  refine ⟨Tame.combine (fun j => (H j).tame) hp,hs.mono fun _ hi => FrameMatch.synth_smooth hi _,
    fun i => synth (fun j => g j i) (π₀ i),?_,?_⟩
  · exact (hr.and hl).mono fun _ hi => FrameMatch.synth_lift hi.1 hi.2 _
  let a := fun i j => π₀ i j • Away.trace B (f₀ i j)
  let d := fun i j => π₀ i j • Away.trace B (g j i)
  have hc (j : Fin k) : Approx R (fun i => a i j) (fun i => d i j) :=
    ⟨(hh j).right.smul (hp j),((hh j).diff.smul (hp j)).congr
      (Eventually.of_forall fun i => (smul_sub _ _ _).symm)⟩
  exact (AlmostFrame.sum_close Finset.univ hc).congr
    (hs.mono fun _ hi => frame_trace hi _)
    (hl.mono fun _ hi => frame_trace (fun j => (hi j).1) _)

end Corner.PacketTests
