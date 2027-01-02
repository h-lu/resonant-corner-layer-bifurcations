module
public import Resonant.FibreAtlas.Pair
public import Resonant.ExtractWave.Pullback

@[expose] public noncomputable section
namespace Corner
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace ExtractWave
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


theorem axial_transport (A : AxialAssembly ν B.d Γ U P₀ 𝓜 β₀.field)
    (hm : ∀ b > (0:ℝ), FibrePull.Samples β₀ U Γ R₀ b l₁) :
    ∃ w y, Tests R₀ ν 𝓜 l₁ w y := by
  obtain ⟨ε,a,ha,hw⟩ := axial_windows A
  obtain ⟨S,hS⟩ := A.control
  obtain ⟨f,G,hG,hc,hf⟩ := hm a ha
  refine ReverseWaves.tests (A₃ := fun i j => profile B.d P₀ 𝓜 (R₀.h i) (G j i))
    (A₄ := fun i j => residual S B.d P₀ 𝓜 (R₀.h i) (l₁ i j) (G j i)) hS ?_ ?_
    (fun j => axial_small hw (hG j) S)
  · intro j
    filter_upwards [R₀.down.eventually hw,regular (hG j)] with i hi hg
    exact hi.response hg S (l₁ i j)
  intro j k
  exact (axial_pair hw (hG j) (hG k) (hc j) (hc k)).congr EventuallyEq.rfl
    ((hf j k).mono fun _ hi => hi.symm)
end ExtractWave

end Corner
