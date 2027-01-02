module
public import Resonant.SquareLift.Subtract

@[expose] public noncomputable section
namespace Corner.SquareLift
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff InnerProductSpace ComplexConjugate NNReal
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
open ChartMeasure
variable {W₁ : Slot → ℝ} {u : Packet l} {ξ : E n} {e : Fin n → Packet l}
  {ψ : Field N} {Λ : Fin n → Field N} {m : ℤ} {φ₀ : ℝ}
open PacketLift Meridian
variable {v w : Packet l} {J : Finset ℤ} {a₁ a₂ : Wave} {m' : ℤ}
open PacketBounds ModelTail
variable {U₁ U₂ : ι → Packet l} {C : ℝ}
variable {g₁ g₂ : ι → Field N}
open PacketMass
variable {a₀ : ι → ℝ} {Y₀ : ι → Wave} {q₀ : ι → Slot} {d₀ : ι × ℤ → Slot → ℂ}
open LiftJets
variable {y₁ : ι → E N}
open Coverage
variable {P₁ : ι → Prop} {r₁ : ι → Z₀}
open LiftError
variable {W₂ : ι → Packet l} {g₃ : ι → Field N}

def squares (R : Regime ι) (𝓜 : Fin l → Cylinder) (U₁ : ι → Packet l) :=
  fun i => packetSquare 𝓜 (R.h i) (U₁ i)

lemma chart (H : PacketLift.Range ν δ Γ U P₀ 𝓜 β ε)
    (hv : Tame R₀ 𝓜 (squares R₀ 𝓜 U₁))
    (hf : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₁ i) (g₁ i))
    (hg : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (squares R₀ 𝓜 U₁ i) (g₂ i))
    (hw : Panel R₀ w₀ ε) (j : Fin l) (n : ℕ) :
    Path R₀ (fun i => tube δ (P₀ j) (w₀ i)) true n
      (fun i => difference β (g₁ i) (g₂ i)) := by
  have hd := H.widths j
  have hr := tail (fun k => (H.sector k).model) hv j (scaled R₀ (𝓜 j) w₀) n
  have hp := compression hd.frame (hw.mono fun _ h => h.1) n
  apply hd.descend hw
  refine ((JetPull.chain (F := fun i => compress (𝓜 j) (R₀.h i)) (a := w₀) hr hp).mul
    (LiftJets.inverse hd hw n)).congr ?_
  filter_upwards [R₀.down.eventually H.ready,hf,hg,hw] with i hi h₁ h₂ h₃
  filter_upwards [continuous_fst.abs.continuousAt.eventually (gt_mem_nhds h₃.2)] with q hq
  exact formula hi h₁ h₂ j hq

theorem spatial (H : PacketLift.Range ν δ Γ U P₀ 𝓜 β ε)
    (hv : Tame R₀ 𝓜 (squares R₀ 𝓜 U₁))
    (hf : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₁ i) (g₁ i))
    (hg : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (squares R₀ 𝓜 U₁ i) (g₂ i))
    (n : ℕ) : Spatial R₀ true δ n (fun i => difference β (g₁ i) (g₂ i)) := by
  refine (of_paths H.geometry (fun y => piecewise H ?_ ?_)).2
  · filter_upwards [hf,hg] with i hi hj x hx
    filter_upwards [away hi x hx,away hj x hx] with z hz hz'
    simp [difference,hz,hz']
  · intro j w hw
    let T := Here δ P₀ ε y j
    exact chart H (LiftError.restrict hv T) (hf.filter_mono (below R₀ T))
      (hg.filter_mono (below R₀ T)) hw j n

end Corner.SquareLift
