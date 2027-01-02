module
public import Resonant.FibreAtlas.Growth
public import Resonant.LiftError.Kernel
public import Resonant.LiftError.Operator

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.LiftError.Kernel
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

theorem axial_computed (H : AxialReady ν δ Γ U P₀ 𝓜 β ε h) (hs : S.L.potential = ν.lower)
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

-- Fibre-weighted version of Resonant.LiftError.Operator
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

lemma axial_action (hm : FibreAtlas.Mild δ U) (H : AxialAssembly ν δ Γ U P₀ 𝓜 β)
    (hy : ∀ᶠ i in R₀.l, y₁ i ∈ δ.closed)
    (hf : ∀ᶠ i in R₀.l, ContDiff ℝ ∞ (g₁ i))
    (hf' : Path R₀ y₁ b₀ (0+2) g₁) :
    Path R₀ y₁ b₀ 0 (fun i => Tphys δ U β (R₀.h i) (g₁ i)) := by
  have hb := JetPull.compact H.geometry.compact H.weight.1 hy 0
  have hl := (laplacian hf hf').mul_left (Run.fixed (Cost.pow R₀ 2))
  refine (((hf'.down.down.mul_left (hm _ _ hy)).sub hl).mul_left (hb.pow 2)).congr ?_
  filter_upwards [R₀.pos] with i hi
  exact Eventually.of_forall (expression hi δ U β (g₁ i))

theorem axial_outer_error (hm : FibreAtlas.Mild δ U) (H : PacketLift.AxialRange ν δ Γ U P₀ 𝓜 β ε)
    (hu : Tame R₀ 𝓜 U₁) (hv : Tame R₀ 𝓜 U₂) (ha : Cost R₀ false a₀)
    (hf : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₁ i) (g₁ i))
    (hg : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₂ i) (g₂ i))
    (hw : Panel R₀ w₀ ε) (j : Fin l)
    (hi : Outer R₀ (scaled R₀ (𝓜 j) w₀)) :
    Path R₀ (fun i => tube δ (P₀ j) (w₀ i)) true 0
      (fun i => error δ U β (R₀.h i) (a₀ i) (g₁ i) (g₂ i)) := by
  have h₁ := LiftJets.axial_physical H hu hf hw j (b₀ := true) (fun _ => hi) (0+2)
  have h₂ := LiftJets.axial_physical H hv hg hw j (b₀ := true) (fun _ => hi) 0
  have ht := axial_action hm H.toAxialAssembly (closed (H.widths j) hw) (hf.mono fun _ h => h.smooth) h₁
  exact (ht.sub (h₁.down.down.mul_left (Run.fixed ha))).sub h₂
end Corner.LiftError
