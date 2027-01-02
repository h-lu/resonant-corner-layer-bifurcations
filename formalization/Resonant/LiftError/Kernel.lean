module
public import Resonant.LiftJets.Physical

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

def error (δ : Data N) (U : Family N) (β : Field N) (h b : ℝ) (f g : Field N) : Field N :=
  fun x => Tphys δ U β h f x - b * f x - g x

lemma central (hp : |p.1| < Rlog h / 2) : CylinderOp.central h (CylinderOp.pairOf p) := by
  change |p.1| < Rlog h
  linarith [abs_nonneg p.1]

lemma factor (H : Fit δ (P₀ j) (𝓜 j) β ε h)
    (hf : Raised δ Γ P₀ 𝓜 ε h u u₁) (hp : |p.1| < Rlog h / 2) :
    CylinderOp.synthesis u j p =
      CylinderOp.factor (𝓜 j) h p.1 p.2.1 *
      ↑(u₁ (place (𝓜 j) (tube δ (P₀ j)) h p)) := by
  have he := hf.transform.scaled H (p := p) (central hp).band
  have hg : PacketLift.mask (𝓜 j) h p = 1 :=
    gate_full H.model H.valid.log (c := 2) (p := CylinderOp.pairOf p)
      (by norm_num) (by change |p.1| ≤ _; linarith)
  unfold cut at he
  rw [hg,one_mul] at he
  rw [CylinderOp.factor,Strip.asWave,← Complex.ofReal_mul]
  exact congrArg Complex.ofReal he

lemma rapid (hu : RealPacket 𝓜 u) (j : Fin l) (φ : ℝ) :
    rapidWave (CylinderOp.slice (CylinderOp.synthesis u j) φ) := by
  rw [CylinderOp.sliced hu j (fun _ h => Packets.off (hu j).1 h)]
  exact sum_rapid _ fun m _ => smul_rapid (Packets.rapid hu j m) _

theorem computed (H : Ready ν δ Γ U P₀ 𝓜 β ε h) (hs : S.L.potential = ν.lower)
    (hf : Raised δ Γ P₀ 𝓜 ε h u u₁) (hg : Raised δ Γ P₀ 𝓜 ε h v u₂)
    (hr : PacketGap.Residual ν 𝓜 h b u v) (j : Fin l) (hp : |p.1| < Rlog h / 2) :
    correct δ U β (𝓜 j) (tube δ (P₀ j)) h b u₁ p =
      u₂ (place (𝓜 j) (tube δ (P₀ j)) h p) := by
  have hd := H.fits j
  have he : CylinderOp.synthesis u j =ᶠ[𝓝 p]
      CylinderOp.wrap (𝓜 j) h (OrthogonalTube.cast (u₁ ∘ tube δ (P₀ j))) :=
    (continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hp)).mono fun _ hi => factor hd hf hi
  have hx := hd.metricScaled hd.valid (p := p) (central hp).band
  have hw := hd.weight (p := p) (central hp).band
  have ht := identify hd.model hd.valid S (central hp) hx hf.smooth.contDiffAt hw he
    (rapid hf.real j p.2.2) δ U b
  have hv := fun k => (H.fits k).valid
  have hq := CylinderOp.forward ⟨S,hs,hv⟩ hs hf.real hg.real hr
  rw [hq.full hv hf.real hg.real j,factor hd hg hp] at ht
  have hn : CylinderOp.factor (𝓜 j) h p.1 p.2.1 ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hd.valid.valU_pos (central hp).band).ne'
  exact Complex.ofReal_injective (mul_left_cancel₀ hn ht.symm)

end Corner.LiftError
