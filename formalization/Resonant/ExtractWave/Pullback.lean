module
public import Resonant.ExtractWave.Pair

@[expose] public noncomputable section
namespace Corner.ExtractWave
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N}   {g : Placement}
variable {l : ℕ} {P₀ : Feet N l} {𝓜 : Fin l → Cylinder} {β : Field N} {j k : Fin l}
  {ι : Type} {R₀ : Away.Regime ι} {w₀ : ι → Slot} {n : ℕ} {S : Meridian.Scale}
open TubeChart
variable {ε η L c₀ : ℝ} {x₀ y₀ : E N} {X₀ : Slot → E N}
open Mixed Away
variable {Z₀ : Type} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  {F : E N → Z₀} {f : ι → E N → Z₀} {b₀ : Bool}
open ChartDomain
variable {δ₂ : Data 2} {δ₃ : Data 3} {Y₂ : ℝ → ℝ → E 2} {Y₃ : ℝ → ℝ → E 3}
  {β₂ : Field 2} {β₃ : Field 3} {L₂ : Slot → E 2} {L₃ : Slot → E 3}
  {s₂ : E 2} {s₃ : E 3} {G : Field N}
variable {u₁ u₂ : Field N} {V₁ V₂ : Fin l → Slot → ℝ} {F₁ F₂ : Slot → ℝ}
open ChartMeasure Locality
variable {W₁ : Slot → ℝ} {u : Packet l} {ξ : E n} {e : Fin n → Packet l}
  {ψ : Field N} {Λ : Fin n → Field N} {m : ℤ} {φ₀ : ℝ}

open PacketLift
variable {f₀ : Field N}
open CylinderOp
open Cluster LogMask
variable {B : Folds.Base N} {β₀ : Weight B} {ℓ : ι → ℝ} {Y₀ G₀ : ι → Field N}
    {x₁ : ι → E N}
open JetEnergy Physical ReverseTransfer
variable {Y₁ G₁ : ι → Field N} {ℓ' : ι → ℝ}
  {l₁ : ι → Fin n → ℝ} {f₁ : ι → Fin n → Field N} {I : Set ℝ}

theorem transport (A : Assembly ν B.d Γ U P₀ 𝓜 β₀.field) (hs : LogTail.Safe β₀ U Γ L)
    (hm : ∀ᶠ i in R₀.l, Modes β₀ U (R₀.h i) (Icc (-L) L) (l₁ i) (f₁ i)) :
    ∃ w y, Tests R₀ ν 𝓜 l₁ w y := by
  obtain ⟨ε,a,ha,hw⟩ := windows A
  obtain ⟨S,hS⟩ := A.control
  have he (j) : ∀ᶠ i in R₀.l, |l₁ i j| ≤ L ∧
      WMode B.d U β₀.field (density N) (R₀.h i) (l₁ i j) (f₁ i j) :=
    hm.mono fun _ hi => ⟨abs_le.mpr (hi.1 j).1,(hi.1 j).2⟩
  have hc j := (he j).mono fun _ hi => hi.2.1
  choose G hG using fun j => LogMask.localize (PacketTrial.setting A) A.label hs ha (he j)
  refine ReverseWaves.tests (A₃ := fun i j => profile B.d P₀ 𝓜 (R₀.h i) (G j i))
    (A₄ := fun i j => residual S B.d P₀ 𝓜 (R₀.h i) (l₁ i j) (G j i)) hS ?_ ?_
    (fun j => small hw (hG j) S)
  · intro j
    filter_upwards [R₀.down.eventually hw,regular (hG j)] with i hi hg
    exact hi.response hg S (l₁ i j)
  intro j k
  exact (pair hw (hG j) (hG k) (hc j) (hc k)).congr EventuallyEq.rfl
    (hm.mono fun i hi => (gram hi j k).symm)

theorem pullback (A : Assembly ν B.d Γ U P₀ 𝓜 β₀.field) :
    ∃ s, Pullback β₀ U ν 𝓜 s := by
  obtain ⟨L,hs⟩ := LogTail.safe β₀ A.calibrated A.label A.reference
  refine ⟨L/2,A.calibrated,fun j => (A.sector j).model,half_pos hs.pos,?_⟩
  intro ι R n l f hm
  rw [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] at hm
  exact transport A hs hm

theorem transfer (A : Assembly ν δ Γ U P₀ 𝓜 β) : Transfer ν δ Γ U P₀ 𝓜 β := by
  let B : Folds.Base N := ⟨δ,A.geometry⟩
  let w : Weight B := ⟨β,A.weight.1,A.weight.2.1⟩
  obtain ⟨s,h⟩ := pullback (β₀ := w) A
  exact PacketTests.transfer A h

end Corner.ExtractWave
