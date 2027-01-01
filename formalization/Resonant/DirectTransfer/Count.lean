module
public import Resonant.DirectTransfer.Project

@[expose] public noncomputable section
namespace Corner.DirectTransfer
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
open BandTransfer ReverseTransfer LogBounds
variable {l₀ : ι → Fin k → ℝ} {f₀ : ι → Fin k → Field N}
    {v₀ p₀ : ι → Fin k → X B} {ℓ : ι → ℝ}
    {F₀ : ι → Frame B m} {M₀ : ι → MatrixR m} {Ξ₀ : ι → Fin k → E m}

def Outgoing (β : Weight B) (U : Family N) (v : Normal) (M : Fin r₀ → Cylinder) (S : ℝ) :=
  ∀ {ι : Type} {R : Regime ι} {k α θ} {L : ℝ}, 0 < L →
    Valid R v M S L k α θ → ∃ (l : ι → Fin k → ℝ), ∃ u p, Trial R β U (levels α θ) l u p

lemma lower (H : Pullback β U ν₀ 𝓜 S) (E : Setting β U (density N))
    (F : Outgoing β U ν₀ 𝓜 S) (hL : 0 < L) (hw : Valid R ν₀ 𝓜 S L k α θ) (m : ℕ) :
    ∀ᶠ i in R.l, WCount B.d U β.field (density N) (R.h i) (levels α θ i) m → k ≤ m := by
  let q (i : ι) := WCount B.d U β.field (density N) (R.h i) (levels α θ i) m
  let T := under R q
  have hw' : Valid T ν₀ 𝓜 S L k α θ := Filter.Eventually.filter_mono (below R q) hw
  obtain ⟨G,M,hg⟩ := slices H E hL hw' (under_mem R q)
  obtain ⟨l,u,p,ht⟩ := F hL hw'
  exact under_iff.mp (AlmostFrame.rank_le (ht.near hg))

theorem compared (H : Pullback β U ν₀ 𝓜 S) (E : Setting β U (density N))
    (F : Outgoing β U ν₀ 𝓜 S) (hL : 0 < L) (hw : Valid R ν₀ 𝓜 S L k α θ) :
    Compared R ν₀ 𝓜 β U S k α θ := by
  apply H.compared hw
  filter_upwards [H.upper hw,exists_small E R α θ,
    (eventually_all_finite (finite_Iic k)).mpr (fun m _ => lower H E F hL hw m)]
    with i hu ⟨m,hm⟩ hl
  have he := hu m hm
  exact (le_antisymm he (hl m he hm)) ▸ hm

end Corner.DirectTransfer
