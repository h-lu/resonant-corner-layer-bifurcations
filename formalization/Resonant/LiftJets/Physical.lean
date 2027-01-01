module
public import Resonant.LiftJets.Outer

@[expose] public noncomputable section
namespace Corner.LiftJets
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

def Panel (R : Regime ι) (w : ι → Slot) (ε : ℝ) :=
  ∀ᶠ i in R.l, w i ∈ box ε ∧ |(w i).1| < ε

def scaled (R : Regime ι) (M : Cylinder) (w : ι → Slot) :=
  fun i => compress M (R.h i) (w i)

lemma inverse (H : Width δ Y M β ε) (hw : Panel R₀ w₀ ε) (n : ℕ) :
    Path R₀ w₀ false n (fun _ p => (M.U p.1 p.2.1)⁻¹) := by
  apply JetPull.compact (compact_box ε) _ (hw.mono fun _ h => h.1)
  intro p hp
  obtain ⟨hb,hc⟩ := H.bounds p.1 (abs_le.mpr hp.1) p.2.1
  obtain ⟨hu,hd⟩ := H.frame.uc (p := (p.1,p.2.1)) hb hc
  have hc' : ContDiffAt ℝ ∞ (fun q : Slot => M.U q.1 q.2.1) p :=
    hd.comp p (f := CylinderOp.pairOf) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  exact hc'.inv hu.ne'

theorem physical (H : PacketLift.Range ν δ Γ U P₀ 𝓜 β ε)
    (hu : Tame R₀ 𝓜 U₁)
    (hf : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₁ i) (g₁ i))
    (hw : Panel R₀ w₀ ε) (j : Fin l)
    (he : b₀ = true → Outer R₀ (scaled R₀ (𝓜 j) w₀)) (n : ℕ) :
    Path R₀ (fun i => tube δ (P₀ j) (w₀ i)) b₀ n g₁ := by
  have hd := H.widths j
  have hc := cut_path (fun k => (H.sector k).model) hu he j n
  have hp := compression hd.frame (hw.mono fun _ hi => hi.1) n
  apply hd.descend hw
  refine ((JetPull.chain (F := fun i => compress (𝓜 j) (R₀.h i)) (a := w₀) hc hp).mul (inverse hd hw n)).congr ?_
  filter_upwards [hf,hw] with i hi hi'
  filter_upwards [continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hi'.2)] with q hq
  rw [hi.transform.chart j q hq,mul_comm,← mul_assoc,inv_mul_cancel₀
    (hd.unit (le_of_lt hq) q.2.1).ne',one_mul]
  rfl

end Corner.LiftJets
