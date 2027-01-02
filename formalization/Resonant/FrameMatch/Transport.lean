module
public import Resonant.FrameMatch.Linear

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
variable {g₀ : ι → Fin k → Field N}

def Forward (β : Weight B) (U : Family N) (v : Normal) (D : Set (E N))
    (P₀ : Feet N r₀) (M : Fin r₀ → Cylinder) (S : ℝ) :=
  ∀ {ι : Type} {R : Regime ι} {k : ℕ} {l : ι → Fin k → ℝ}
    {I : ι → Set ℝ} {e : ι → Fin k → Packet r₀},
    (∀ᶠ i in R.l, Basis v M (R.h i) (I i) (l i) (e i)) →
    (∀ᶠ i in R.l, ∀ j, |l i j| ≤ S) →
    ∃ (g : ι → Fin k → Field N) (u p : ι → Fin k → X B),
      Trial R β U I l u p ∧ ∀ᶠ i in R.l, Lift B D P₀ M (R.h i) (e i) (g i) (u i)

lemma choose_modes (H : Pullback β U ν₀ 𝓜 S) (hw : Valid R ν₀ 𝓜 S L k α θ) :
    ∃ (l : ι → Fin k → ℝ) (e : ι → Fin k → Packet r₀),
      (∀ᶠ i in R.l, Basis ν₀ 𝓜 (R.h i) (levels α θ i) (l i) (e i)) ∧
      (∀ᶠ i in R.l, ∀ j, |l i j| ≤ S) := by
  have h : ∀ᶠ i in R.l, ∃ (l : Fin k → ℝ) (e : Fin k → Packet r₀),
      Basis ν₀ 𝓜 (R.h i) (levels α θ i) l e := by
    filter_upwards [hw,FieldEnergy.systems H.calibrated H.models R] with i hi ⟨P⟩
    obtain ⟨e,he,l,hl⟩ := PacketFrame.basis P hi.2.2.2.1
    exact ⟨l,e,he,hl⟩
  obtain ⟨l,e,he⟩ := select₂ h
  exact ⟨l,e,he,(hw.and he).mono fun _ hi j => inside hi.1 (hi.2.modes j).1⟩

lemma Forward.outgoing (F : Forward β U ν₀ D P₀ 𝓜 S) (H : Pullback β U ν₀ 𝓜 S) :
    Outgoing β U ν₀ 𝓜 S := by
  intro ι R k α θ L _ hw
  obtain ⟨l,e,he,hl⟩ := choose_modes H hw
  obtain ⟨g,u,p,ht,_⟩ := F he hl
  exact ⟨l,u,p,ht⟩

theorem Forward.linear (F : Forward β U ν₀ D P₀ 𝓜 S) (H : Pullback β U ν₀ 𝓜 S)
    (E : Setting β U (density N)) (hL : 0 < L) (hw : Valid R ν₀ 𝓜 S L k α θ)
    (hf : ∀ᶠ i in R.l, StaticFrames.Ready β U (density N) (R.h i) (levels α θ i) (f₀ i)) :
    ∃ e g, Linear R ν₀ D U P₀ 𝓜 β (levels α θ) f₀ e g := by
  obtain ⟨l,e,he,hl⟩ := choose_modes H hw
  obtain ⟨g,u,p,ht,hg⟩ := F he hl
  obtain ⟨A,M,hA⟩ := slices H E hL hw (hf.mono fun _ hi => hi.1.1)
  have hs : ∀ᶠ i in R.l, ∃ x, ∃ _ : Unit,
      Coordinates β U (R.h i) (f₀ i) (A i) (M i) x :=
    (hA.and hf).mono fun _ h => (h.1.coordinates h.2.1).imp fun _ hx => ⟨(),hx⟩
  obtain ⟨x,_,hx⟩ := select₂ hs
  obtain ⟨d,hd⟩ := adjust ht hA E (fun j => constant_rate (S := S)
    (hl.mono fun _ hi => (Real.norm_eq_abs _).le.trans (hi j)))
  refine ⟨_,_,FrameMatch.linear (x₀ := x) (e₀ := e) (g₀ := g) E ?_ hd⟩
  filter_upwards [FieldEnergy.systems H.calibrated H.models R,he,hg,hf,hx] with i h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

def Products (β : Weight B) (U : Family N) (v : Normal) (D : Set (E N))
    (P₀ : Feet N r₀) (M : Fin r₀ → Cylinder) (S : ℝ) :=
  ∀ {ι : Type} {R : Regime ι} {k α θ} {L : ℝ} {f : ι → Fin k → Field N} {e g},
    0 < L → Valid R v M S L k α θ → Linear R v D U P₀ M β (levels α θ) f e g →
    NonlinearTest R v U M β α θ f e

theorem transfer (E : Setting β U (density N)) (H : Pullback β U ν₀ 𝓜 S)
    (F : Forward β U ν₀ D P₀ 𝓜 S) (G : Products β U ν₀ D P₀ 𝓜 S) :
    Transfer ν₀ B.d D U P₀ 𝓜 β.field := by
  apply BandTransfer.transfer (S := S)
  refine ⟨H.calibrated,H.models,E,H.pos,fun hL hw => compared H E (F.outgoing H) hL hw,?_⟩
  intro ι R k α θ L hL hw f hf
  obtain ⟨e,g,he⟩ := F.linear H E hL hw hf
  exact ⟨e,he.aligned (G hL hw he)⟩

end Corner.FrameMatch
