module
public import Resonant.EndGraph.Align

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

namespace Graph
variable (H : Graph R ν₀ Y₀ β U P₃ L P A₁ e₁)
include H

lemma slices :
    ∀ᶠ m : ℝ in atTop, ∀ᶠ m₀ : ℝ in atTop, ∀ᶠ i in R.l, ∀ t, |t| ≤ R.h i ^ P →
      ClusterSlice B.d U β.field (density N) (R.h i) (timeH (R.h i) t) t m m₀
        (CenterMotion.interval R i) (A₁ i).chart := by
  obtain ⟨_,_,_,_,_,C⟩ := H.control
  exact resize C

lemma bounds (n : ℕ) :
    ∀ᶠ a : ℝ in atTop, ∀ᶠ i in R.l, BoundOK B (R.h i) L P (A₁ i) n a := by
  obtain ⟨_,_,_,_,_,C⟩ := H.control
  exact (C.bounds n).mono fun _ ha => boxes_iff.mp ha

lemma flat (n : ℕ) (K : ℝ) :
    ∀ᶠ i in R.l, FlatOK B (R.h i) P (A₁ i) n K := by
  obtain ⟨_,_,_,_,_,C⟩ := H.control
  exact boxes_iff.mp (C.flat_chart n K)

lemma original :
    ∃ L₀, ∀ᶠ i in R.l, SliceOK B U β.field (density N) (R.h i)
      (CenterMotion.interval R i) true L L₀ P (A₁ i) := by
  obtain ⟨L₀,_,_,_,_,C⟩ := H.control
  exact ⟨L₀,boxes_iff.mp C.slices⟩

lemma full (G : Source ν₀ Y₀ L₁ ψ β U P₃) (hc : CentersAt R Y₀ L₁ n₁ m₁ k) :
    ∀ᶠ m : ℝ in atTop, ∀ᶠ m₀ : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ᶠ i in R.l,
      ∃ off : ℕ, ∀ t, |t| ≤ R.h i ^ p →
        ClusterSlice B.d U β.field (density N) (R.h i) (timeH (R.h i) t) t m m₀
          (CenterMotion.interval R i) (A₁ i).chart ∧
        WCount B.d U β.field (density N) (timeH (R.h i) t) (Iio 0 \ CenterMotion.interval R i) off := by
  filter_upwards [H.slices] with m hm
  filter_upwards [hm] with m₀ hm₀
  filter_upwards [G.off hc,eventually_ge_atTop P] with p ho hp
  filter_upwards [hm₀,ho,R.scale] with i hi h₀ hs
  obtain ⟨off,hb⟩ := h₀
  exact ⟨off,fun t ht => ⟨hi t (ht.trans (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hp)),
    hb t ht⟩⟩

end Graph

end Corner.EndGraph
