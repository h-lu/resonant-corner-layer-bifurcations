module
public import Resonant.LiftError.Core
public import Resonant.Annulus.Lap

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

lemma potential (H : Assembly ν δ Γ U P₀ 𝓜 β)
    (hy : ∀ᶠ i in R₀.l, y₁ i ∈ δ.closed) (n : ℕ) :
    Path R₀ y₁ false n (fun i => Z δ U (R₀.h i)) := by
  have hh := JetPull.timed_path (B := ⟨δ,H.geometry⟩) H.calibrated H.label H.reference
    (σ := fun _ => 0) (R := R₀) tendsto_const_nhds hy n
  let T : E N →L[ℝ] ℝ × E N := (0 : E N →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
  refine (Run.pre (f := JetPull.timed δ U R₀) (σ := y₁) T hh).congr ?_
  exact Eventually.of_forall fun i => Eventually.of_forall fun x => by
    change _ = Z δ U (timeH (R₀.h i) 0) x
    rw [Isolate.time_zero]

lemma laplacian (hf : ∀ᶠ i in R₀.l, ContDiff ℝ ∞ (g₁ i))
    (hf' : Path R₀ y₁ b₀ (n+2) g₁) :
    Path R₀ y₁ b₀ n (fun i => Lap (g₁ i)) := by
  refine Run.of_iterated (hf.mono fun _ hi => (Annulus.lap_reg hi).contDiffAt) ?_
  intro k hk
  refine Cost.of_le ((Rate.const R₀ (Annulus.cost_nn N)).prod
    (hf'.iterated (k+2) (by omega)) (Eventually.of_forall fun _ => norm_nonneg _)) ?_
  exact hf.mono fun i hi => Annulus.lap_jet hi (y₁ i) k

lemma expression (hh : 0 < h) (δ : Data N) (U : Family N) (β g : Field N) (x : E N) :
    Tphys δ U β h g x = β x ^ 2 * (Z δ U h x * g x - h ^ 2 * Lap g x) := by
  unfold Tphys P Lin Z
  field_simp
  ring

lemma action (H : Assembly ν δ Γ U P₀ 𝓜 β)
    (hy : ∀ᶠ i in R₀.l, y₁ i ∈ δ.closed)
    (hf : ∀ᶠ i in R₀.l, ContDiff ℝ ∞ (g₁ i))
    (hf' : Path R₀ y₁ b₀ (n+2) g₁) :
    Path R₀ y₁ b₀ n (fun i => Tphys δ U β (R₀.h i) (g₁ i)) := by
  have hb := JetPull.compact H.geometry.compact H.weight.1 hy n
  have hl := (laplacian hf hf').mul_left (Run.fixed (Cost.pow R₀ 2))
  refine (((hf'.down.down.mul_left (potential H hy n)).sub hl).mul_left (hb.pow 2)).congr ?_
  filter_upwards [R₀.pos] with i hi
  exact Eventually.of_forall (expression hi δ U β (g₁ i))

theorem outer_error (H : PacketLift.Range ν δ Γ U P₀ 𝓜 β ε)
    (hu : Tame R₀ 𝓜 U₁) (hv : Tame R₀ 𝓜 U₂) (ha : Cost R₀ false a₀)
    (hf : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₁ i) (g₁ i))
    (hg : ∀ᶠ i in R₀.l, Raised δ Γ P₀ 𝓜 ε (R₀.h i) (U₂ i) (g₂ i))
    (hw : Panel R₀ w₀ ε) (j : Fin l)
    (hi : Outer R₀ (scaled R₀ (𝓜 j) w₀)) (n : ℕ) :
    Path R₀ (fun i => tube δ (P₀ j) (w₀ i)) true n
      (fun i => error δ U β (R₀.h i) (a₀ i) (g₁ i) (g₂ i)) := by
  have h₁ := LiftJets.physical H hu hf hw j (b₀ := true) (fun _ => hi) (n+2)
  have h₂ := LiftJets.physical H hv hg hw j (b₀ := true) (fun _ => hi) n
  have ht := action H.toAssembly (closed (H.widths j) hw) (hf.mono fun _ h => h.smooth) h₁
  exact (ht.sub (h₁.down.down.mul_left (Run.fixed ha))).sub h₂

end Corner.LiftError
