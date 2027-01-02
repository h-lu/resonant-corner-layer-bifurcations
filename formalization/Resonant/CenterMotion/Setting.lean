module
public import Resonant.CenterRank.Band
public import Resonant.ExtractWave.Pullback

@[expose] public noncomputable section
namespace Corner.CenterMotion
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

def CentersAt (R : Regime ι) (Y : Cylinder) (L : Corner.Levels) (n m : ι → ℕ) (k : ℕ) :=
  ∀ᶠ i in R.l, MeanWindow.Center Y L (R.h i) (n i) (m i) ∧ CenterRank.rank (m i) = k

structure Source (v : Normal) (Y : Cylinder) (L : Corner.Levels) (ψ : Traveling)
    (β : Weight B) (U : Family N) (P : Feet N 1) : Prop where
  assembly : TubeChart.Assembly v B.d B.d.surface U P (CenterRank.single Y) β.field
  waves : Waves v Y L ψ
  sep : MeanWindow.Separate v Y

def lower (R : Regime ι) := fun i => -(R.h i ^ 9)
def upper (R : Regime ι) := fun i => R.h i ^ 9
def interval (R : Regime ι) := levels (lower R) (upper R)
def Wide (β : Weight B) (U : Family N) (c : Line) (h a : ℝ) (k : ℕ) :=
  WCount B.d U β.field c h (Icc (-a) a) k ∧
  ∀ μ f, WMode B.d U β.field c h μ f → |μ| ≤ a/4 ∨ 2*a ≤ |μ|

namespace Source
variable (G : Source ν₀ Y₀ L₁ ψ β U P₃)
include G

lemma model : ModelSmooth Y₀ := (G.assembly.sector 0).model
lemma hv : Calibrated ν₀ := G.assembly.calibrated
lemma setting : Setting β U (density N) := PacketTrial.setting G.assembly

lemma data : ∃ S, Pullback β U ν₀ (CenterRank.single Y₀) S ∧
    Input ν₀ B.d.surface U P₃ (CenterRank.single Y₀) β S := by
  obtain ⟨S,H⟩ := ExtractWave.pullback (β₀ := β) G.assembly
  have F : Forward β U ν₀ B.d.surface P₃ (CenterRank.single Y₀) S :=
    PacketTrial.forward G.assembly H.pos.le
  refine ⟨S,H,H.calibrated,H.models,G.setting,H.pos,fun hL hw =>
    DirectTransfer.compared H G.setting (F.outgoing H) hL hw,?_⟩
  intro ι R k α θ L hL hw f hf
  obtain ⟨e,g,he⟩ := F.linear H G.setting hL hw hf
  exact ⟨e,he.aligned (PacketTests.products G.assembly H.pos.le hL hw he)⟩

lemma window (hc : CentersAt R Y₀ L₁ n₁ m₁ k) (hs : 0 < S) :
    BandTransfer.Valid R ν₀ (CenterRank.single Y₀) S 10 k (lower R) (upper R) ∧
    ∀ᶠ i in R.l, Corner.Covers ν₀ (CenterRank.single Y₀) (R.h i) (lower R i) (upper R i) 8 := by
  have he := R.down.eventually (CenterRank.band G.hv G.model G.waves G.sep)
  refine ⟨?_,(he.and hc).mono fun i hi => (hi.1 _ _ hi.2.1).2⟩
  filter_upwards [he,hc,R.down.eventually (Azimuth.small_pow (k := 9) (by decide) hs)]
    with i hi hc' ht
  have hu := (hi _ _ hc'.1).1
  rw [hc'.2] at hu
  exact ⟨neg_lt_neg ht,ht,hu⟩

end Source

end Corner.CenterMotion
