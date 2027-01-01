module
public import Resonant.BandTransfer.Density

@[expose] public noncomputable section
namespace Corner.BandTransfer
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

def Window (v : Normal) (M : Fin r₀ → Cylinder) (S L : ℝ) (k : ℕ)
    (h a t : ℝ) :=
  -S < a ∧ t < S ∧ IsBand v M h a t L k

def levels (α θ : ι → ℝ) (i : ι) := Icc (α i) (θ i)

def cover (R : Regime ι) (v : Normal) (M : Fin r₀ → Cylinder) (α θ : ι → ℝ) (n : ℕ)
    (i : ι) :=
  Corner.Covers v M (R.h i) (α i) (θ i) (n+1)

def Valid (R : Regime ι) (v : Normal) (M : Fin r₀ → Cylinder) (S L : ℝ)
    (k : ℕ) (α θ : ι → ℝ) :=
  ∀ᶠ i in R.l, Window v M S L k (R.h i) (α i) (θ i)

lemma cover_mono {L' : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (hL : L ≤ L')
    (hc : Corner.Covers ν₀ 𝓜 h a t L) : Corner.Covers ν₀ 𝓜 h a t L' :=
  fun l u hu he => hc l u hu (he.trans (Real.rpow_le_rpow_of_exponent_ge hh h₁ hL))

lemma contained (R : Regime ι) (v : Normal) (M : Fin r₀ → Cylinder) (α θ : ι → ℝ) (L : ℝ) :
    ∃ n, ∀ᶠ i in R.l, Corner.Covers v M (R.h i) (α i) (θ i) L → cover R v M α θ n i := by
  obtain ⟨n,hn⟩ := exists_nat_gt L
  exact ⟨n,R.scale.mono fun _ hi => cover_mono hi.1 hi.2 (by linarith)⟩

structure Compared (R : Regime ι) (v : Normal) (M : Fin r₀ → Cylinder)
    (β : Weight B) (U : Family N) (S : ℝ) (k : ℕ) (α θ : ι → ℝ) : Prop where
  counts : ∀ᶠ i in R.l, WCount B.d U β.field (density N) (R.h i) (levels α θ i) k
  gaps : ∀ n, ∃ a : ℝ, ∀ᶠ i in (under R (cover R v M α θ n)).l,
    Static β U (density N) (R.h i) (R.h i ^ a) S (levels α θ i) k

lemma Compared.charts (E : Setting β U (density N)) (hS : 0 < S)
    (H : Compared R ν₀ 𝓜 β U S k α θ) :
    ∃ A : ι → ChartData B k,
      (∀ᶠ i in R.l, StaticFrames.Ready β U (density N) (R.h i) (levels α θ i) ((A i).basis 0)) ∧
      ∀ n, Charts (under R (cover R ν₀ 𝓜 α θ n)) β U (density N) (levels α θ) A :=
  simultaneous E hS (H.counts.mono fun _ h => ⟨bddAbove_Icc,h⟩) H.gaps

structure Aligned (R : Regime ι) (v : Normal) (D : Set (E N)) (U : Family N)
    (P₀ : Feet N r₀) (M : Fin r₀ → Cylinder) (β : Weight B)
    (α θ : ι → ℝ) (f : ι → Fin k → Field N) (e : ι → Fin k → Packet r₀) : Prop where
  basis : ∀ᶠ i in R.l, MFrame v M (R.h i) (levels α θ i) (e i)
  close : ∀ (j : ℕ) (K : ℝ), ∀ᶠ i in R.l, ∀ l, ∃ g, CutoffLift B.d D P₀ M (R.h i) (e i l) g ∧
    SpatialBound B.d.closed (g - f i l) j (R.h i ^ K)
  entries : ∀ K : ℝ, ∀ᶠ i in R.l, ∀ l j,
    |FieldEnergy.entry B.d U β.field (density N) (R.h i) (f i) l j -
      packetForm v M (R.h i) (e i l) (e i j)| ≤ R.h i ^ K
  test : ∀ n (K : ℝ), ∀ᶠ i in (under R (cover R v M α θ n)).l,
    ∀ ξ : E k, ‖ξ‖ ≤ 1 → FieldEnergy.Test v B U β (density N) M (R.h i) (f i) (e i) ξ (R.h i ^ K)

end Corner.BandTransfer
