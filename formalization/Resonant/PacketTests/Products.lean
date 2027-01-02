module
public import Resonant.PacketTests.Test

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

lemma unit {P : ι → E k → Prop}
    (h : ∀ u : ι → E k, (∀ j, Cost R false (fun i => u i j)) → ∀ᶠ i in R.l, P i (u i)) :
    ∀ᶠ i in R.l, ∀ ξ : E k, ‖ξ‖ ≤ 1 → P i ξ := by
  have he (i) : ∃ ξ : E k, ‖ξ‖ ≤ 1 ∧ (P i ξ → ∀ η : E k, ‖η‖ ≤ 1 → P i η) := by
    by_cases ht : ∀ η : E k, ‖η‖ ≤ 1 → P i η
    · exact ⟨0,by simp,fun _ => ht⟩
    push Not at ht
    obtain ⟨ξ,hξ,hn⟩ := ht
    exact ⟨ξ,hξ,fun hp => (hn hp).elim⟩
  choose u hu hp using he
  have hc : Cost R false u := constant_rate (Eventually.of_forall hu)
  exact (h u (fun j => hc.clm (EuclideanSpace.proj j))).mono fun i hi => hp i hi

lemma narrow (hs : Spatial R true B.d n g₁) (P : ι → Prop) :
    Spatial (under R P) true B.d n g₁ := by
  obtain ⟨a,ha,hb⟩ := hs
  exact ⟨a,fun K => (ha K).filter_mono (below R P),hb.filter_mono (below R P)⟩

theorem products (A : TubeChart.Assembly ν₀ B.d D U P₀ 𝓜 β.field) (hS : 0 ≤ S) :
    FrameMatch.Products β U ν₀ D P₀ 𝓜 S := by
  obtain ⟨ε,hε⟩ := PacketLift.choose_width A
  obtain ⟨S₁,hc⟩ := A.control
  intro ι R k α θ L f e g _ hw H n K
  let P := BandTransfer.cover R ν₀ 𝓜 α θ n
  let Q := under R P
  have ho := below R P
  have hf : ∀ᶠ i in Q.l, MFrame ν₀ 𝓜 (Q.h i) (levels α θ i) (e i) := H.model.filter_mono ho
  have hd := hc.frame hf hS ((hw.filter_mono ho).mono fun _ hi _ h => inside hi h)
  have hm (j : Fin k) : Matched Q B D P₀ 𝓜 (fun i => e i j) (fun i => f i j) :=
    from_close hε (hd j) ((H.physical.filter_mono ho).mono fun _ hi => hi.2 j)
      (g₂ := fun i => g i j) ((H.lift.filter_mono ho).mono fun _ hi => hi j)
      (narrow (B := B) (H.spatial j 0) P)
  have hg : ∀ᶠ i in Q.l, PacketBounds.Gap ν₀ 𝓜 (Q.h i) (n+1) (levels α θ i) := under_mem R P
  exact unit fun _ h => test hε hc hm hf hg h K

theorem transfer (A : TubeChart.Assembly ν₀ B.d D U P₀ 𝓜 β.field)
    (H : ReverseTransfer.Pullback β U ν₀ 𝓜 S) :
    Transfer ν₀ B.d D U P₀ 𝓜 β.field :=
  FrameMatch.transfer (PacketTrial.setting A) H
    (PacketTrial.forward A H.pos.le) (products A H.pos.le)

end Corner.PacketTests
