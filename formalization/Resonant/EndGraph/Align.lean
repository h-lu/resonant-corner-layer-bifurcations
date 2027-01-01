module
public import Resonant.EndGraph.Patch

@[expose] public noncomputable section
namespace Corner.EndGraph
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
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B}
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

open FrameMatch
variable {Y₀ : Cylinder} {L₁ : Corner.Levels} {ψ : Traveling} {n₁ m₁ : ι → ℕ}
  {P₃ : Feet N 1} {k₁ : ι → Cluster.Levels k}

open CenterMotion Mixed
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var
  shrink_fst inv_power)
variable {P d₁ X₁ X₂ : ℝ} {e₁ : ι → Fin k → Packet 1} {F₁ : ι → ℝ → Frame B k}
    {M₁ : ι → ℝ → MatrixR k}

structure Graph (R : Regime ι) (v : Normal) (Y : Cylinder) (β : Weight B)
    (U : Family N) (P₃ : Feet N 1) (L P : ℝ) (A : ι → ChartData B k)
    (e : ι → Fin k → Packet 1) : Prop where
  pos : 0 < L
  time : 0 < P
  control : ∃ L₀ δ F M d, Control R β U L L₀ P δ F M d A
  align : Aligned R v B.d.surface U P₃ (CenterRank.single Y) β (lower R) (upper R)
    (fun i => (A i).basis 0) e
  covers : ∀ᶠ i in R.l, Corner.Covers v (CenterRank.single Y) (R.h i) (lower R i) (upper R i) 8

lemma exists_graph (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ k) :
    ∃ L P, ∃ A : ι → ChartData B k, ∃ e, Graph R ν₀ Y₀ β U P₃ L P A e := by
  obtain ⟨S,H,F⟩ := G.data
  obtain ⟨hw,hv⟩ := G.window hc H.pos
  obtain ⟨L,hL,h⟩ := ((eventually_gt_atTop (0:ℝ)).and ((G.windows hc).constructed G.setting)).exists
  obtain ⟨L₀,h₀⟩ := h.exists
  obtain ⟨P,hP,δ,F₁,M₁,d,A,C⟩ := ((eventually_gt_atTop (0:ℝ)).and h₀).exists
  obtain ⟨e,he⟩ := F.align (by norm_num) hw _ (charts C).ready
  exact ⟨L,P,A,e,hL,hP,⟨L₀,δ,F₁,M₁,d,C⟩,he,hv⟩

namespace Graph
variable (H : Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
include H

lemma static : StaticFrames.Charts R β U (density N) (CenterMotion.interval R) A₁ := by
  obtain ⟨_,_,_,_,_,C⟩ := H.control
  exact charts C

lemma tested (K : ℝ) :
    ∀ᶠ i in R.l, FieldEnergy.Tested ν₀ B U β (density N) (CenterRank.single Y₀) (R.h i)
      ((A₁ i).basis 0) (e₁ i) (R.h i ^ K) := by
  filter_upwards [H.align.entries K,under_iff.mp (H.align.test 7 K),H.covers] with i he ht hc
  refine ⟨he,ht ?_⟩
  unfold BandTransfer.cover
  norm_num
  exact hc

theorem energy (G : Source ν₀ Y₀ L₁ ψ β U P₃) (K : ℝ) :
    ∀ᶠ i in R.l, EnergyError ν₀ B.d U (CenterRank.single Y₀) β.field (R.h i) (e₁ i)
      (A₁ i).chart (R.h i ^ K) ∧
      TaylorMatch ν₀ B.d U (CenterRank.single Y₀) β.field (R.h i) (e₁ i)
        (A₁ i).chart (R.h i ^ K) := by
  apply FieldEnergy.match_energy G.hv (fun _ => G.model) H.static.1 _ H.tested
  filter_upwards [H.align.basis,H.covers,R.pos] with i hf hc hp
  exact ⟨hf,PacketMaps.covers_null hp hc⟩

end Graph

end Corner.EndGraph
