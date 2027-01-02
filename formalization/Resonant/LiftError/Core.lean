module
public import Resonant.LiftError.Kernel

@[expose] public noncomputable section
namespace Corner.LiftError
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

def Inner (R : Regime ι) (w : ι → Slot) :=
  ∀ᶠ i in R.l, |(w i).1| < Rlog (R.h i) / 2

lemma local_eq (H : Ready ν δ Γ U P₀ 𝓜 β ε h) (hs : S.L.potential = ν.lower)
    (hf : Raised δ Γ P₀ 𝓜 ε h u u₁) (hg : Raised δ Γ P₀ 𝓜 ε h v u₂)
    (hr : PacketGap.Residual ν 𝓜 h b u v) (j : Fin l)
    (hp : |(compress (𝓜 j) h p).1| < Rlog h / 2) :
    error δ U β h b u₁ u₂ (tube δ (P₀ j) p) =
      -(miss δ U (𝓜 j) (tube δ (P₀ j)) h (compress (𝓜 j) h p) *
        β (tube δ (P₀ j) p) ^ 2 * u₁ (tube δ (P₀ j) p)) := by
  have ht := computed H hs hf hg hr j hp
  unfold correct place at ht
  rw [expand_compact (H.fits j).valid] at ht
  unfold error
  dsimp only at ht
  linarith

lemma closed (H : Width δ Y M β ε) (hw : Panel R₀ w₀ ε) :
    ∀ᶠ i in R₀.l, tube δ Y (w₀ i) ∈ δ.closed :=
  hw.mono fun _ hi => subset_closure (H.interior hi.2.le)

theorem inner_error (H : PacketLift.Range ν δ Γ U P₀ 𝓜 β ε) (hs : S.L.potential = ν.lower)
    (hu : Tame R₀ 𝓜 U₁)
    (hf : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₁ i) (g₁ i))
    (hg : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₂ i) (g₂ i))
    (hr : ∀ᶠ i in R₀.l, PacketGap.Residual ν 𝓜 (R₀.h i) (a₀ i) (U₁ i) (U₂ i))
    (hw : Panel R₀ w₀ ε) (j : Fin l)
    (hi : Inner R₀ (scaled R₀ (𝓜 j) w₀)) (n : ℕ) :
    Path R₀ (fun i => tube δ (P₀ j) (w₀ i)) true n
      (fun i => error δ U β (R₀.h i) (a₀ i) (g₁ i) (g₂ i)) := by
  have hd := H.widths j
  have hm := H.error j (w₀ := scaled R₀ (𝓜 j) w₀)
    (R₀ := R₀) (hi.mono fun _ h => (central h).band) n
  have hb := JetPull.compact (compact_box ε) (f := β ∘ tube δ (P₀ j))
    (fun p hp => (H.weight.1 _ (subset_closure (hd.interior (abs_le.mpr hp.1)))).comp p
      hd.smooth.contDiffAt) (hw.mono fun _ h => h.1) n
  have hc := compression hd.frame (hw.mono fun _ h => h.1) n
  have ht := JetPull.chain (F := fun i => compress (𝓜 j) (R₀.h i)) (a := w₀) hm hc
  have hp := LiftJets.physical H hu hf hw j (b₀ := false) (by simp) n
  have hf' := JetPull.chain (F := fun _ => tube δ (P₀ j)) (a := w₀) hp
    (JetPull.compact (compact_box ε) (fun _ _ => hd.smooth.contDiffAt) (hw.mono fun _ h => h.1) n)
  apply hd.descend hw
  refine ((ht.mul (hb.pow 2)).mul hf').neg.congr ?_
  filter_upwards [R₀.down.eventually H.ready,hf,hg,hr,hi,hc.reg] with i h₀ h₁ h₂ h₃ h₄ h₅
  filter_upwards [h₅.continuousAt.fst.abs.eventually (gt_mem_nhds h₄)] with q hq
  exact local_eq h₀ hs h₁ h₂ h₃ j hq

end Corner.LiftError
