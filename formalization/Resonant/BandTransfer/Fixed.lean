module
public import Resonant.BandTransfer.Window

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

def Construct (R : Regime ι) (v : Normal) (D : Set (E N)) (U : Family N)
    (P₀ : Feet N r₀) (M : Fin r₀ → Cylinder) (β : Weight B)
    (α θ : ι → ℝ) (e : ι → Fin k → Packet r₀) (C : ι → ClusterChart N k) :=
  (∀ᶠ i in R.l, TransferAt v B.d U M β.field (R.h i) (α i) (θ i) k (e i) (C i)) ∧
  (∀ j (K : ℝ), ∀ᶠ i in R.l, TransferError v B.d D U P₀ M β.field (R.h i) (e i) (C i) j (R.h i ^ K)) ∧
  ∀ r : ℝ,
    (∀ᶠ T : ℝ in atTop, ∀ᶠ T₀ : ℝ in atTop, ∀ᶠ i in R.l,
      Corner.Covers v M (R.h i) (α i) (θ i) r →
        ClusterSlice B.d U β.field (density N) (R.h i) (R.h i) 0 T T₀ (levels α θ i) (C i)) ∧
    ∀ K : ℝ, ∀ᶠ i in R.l, Corner.Covers v M (R.h i) (α i) (θ i) r →
      EnergyError v B.d U M β.field (R.h i) (e i) (C i) (R.h i ^ K) ∧
      TaylorMatch v B.d U M β.field (R.h i) (e i) (C i) (R.h i ^ K)

lemma chosen (hv : Calibrated ν₀) (hM : ∀ i, ModelSmooth (𝓜 i))
    (hf : ∀ᶠ i in R.l, StaticFrames.Ready β U (density N) (R.h i) (levels α θ i) ((A₁ i).basis 0))
    (hc : ∀ n, Charts (under R (cover R ν₀ 𝓜 α θ n)) β U (density N) (levels α θ) A₁)
    (ha : Aligned R ν₀ D U P₀ 𝓜 β α θ (fun i => (A₁ i).basis 0) e₀) :
    Construct R ν₀ D U P₀ 𝓜 β α θ e₀ (fun i => (A₁ i).chart) := by
  refine ⟨(ha.basis.and hf).mono (fun _ h => ⟨h.1,h.2.1,h.2.2⟩),
    fun j K => ((ha.close j K).and (ha.entries K)).mono (fun _ h => ⟨h.1,h.2⟩),fun r => ?_⟩
  obtain ⟨n,hn⟩ := contained R ν₀ 𝓜 α θ r
  constructor
  · filter_upwards [(hc n).2] with T hT
    filter_upwards [hT] with T₀ h₀
    filter_upwards [under_iff.mp h₀,hn] with i hi hh
    exact fun hv => hi (hh hv)
  · intro K
    let p := cover R ν₀ 𝓜 α θ n
    have h₁ : ∀ᶠ i in (under R p).l, MFrame ν₀ 𝓜 (R.h i) (levels α θ i) (e₀ i) ∧
        Packets.CoversNull ν₀ 𝓜 (R.h i) (levels α θ i) := by
      apply under_iff.mpr
      filter_upwards [ha.basis,R.pos] with i hi hp h
      exact ⟨hi,PacketMaps.covers_null hp h⟩
    have h₂ (J : ℝ) : ∀ᶠ i in (under R p).l,
        FieldEnergy.Tested ν₀ B U β (density N) 𝓜 (R.h i) ((A₁ i).basis 0) (e₀ i) (R.h i ^ J) :=
      ((Filter.Eventually.filter_mono (below R p) (ha.entries J)).and (ha.test n J)).mono
        (fun _ h => ⟨h.1,h.2⟩)
    filter_upwards [under_iff.mp (FieldEnergy.match_energy hv hM (hc n).1 h₁ h₂ K),hn] with i hi hh
    exact fun hv => hi (hh hv)

structure Input (v : Normal) (D : Set (E N)) (U : Family N)
    (P₀ : Feet N r₀) (M : Fin r₀ → Cylinder) (β : Weight B) (S : ℝ) : Prop where
  calibrated : Calibrated v
  models : ∀ i, ModelSmooth (M i)
  setting : Setting β U (density N)
  pos : 0 < S
  compare : ∀ {ι : Type} {R : Regime ι} {k α θ} {L : ℝ}, 0 < L → Valid R v M S L k α θ →
    Compared R v M β U S k α θ
  align : ∀ {ι : Type} {R : Regime ι} {k α θ} {L : ℝ}, 0 < L → Valid R v M S L k α θ →
    ∀ f : ι → Fin k → Field N,
      (∀ᶠ i in R.l, StaticFrames.Ready β U (density N) (R.h i) (levels α θ i) (f i)) →
        ∃ e, Aligned R v D U P₀ M β α θ f e

theorem fixed (H : Input ν₀ D U P₀ 𝓜 β S) (hL : 0 < L) (hw : Valid R ν₀ 𝓜 S L k α θ) :
    ∃ e : ι → Fin k → Packet r₀, ∃ C, Construct R ν₀ D U P₀ 𝓜 β α θ e C := by
  obtain ⟨A,hA,hB⟩ := (H.compare hL hw).charts H.setting H.pos
  obtain ⟨e,he⟩ := H.align hL hw _ hA
  exact ⟨e,_,chosen H.calibrated H.models hA hB he⟩

end Corner.BandTransfer
