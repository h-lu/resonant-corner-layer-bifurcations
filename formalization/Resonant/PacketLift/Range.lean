module
public import Resonant.ChartMeasure.Product

@[expose] public noncomputable section
namespace Corner.PacketLift
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}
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


structure Range (ν : Normal) (δ : Data N) (Γ : Set (E N)) (U : Family N)
    (P₀ : Feet N l) (𝓜 : Fin l → Cylinder) (β : Field N) (ε : ℝ) : Prop
    extends Assembly ν δ Γ U P₀ 𝓜 β where
  pos : 0 < ε
  lt : ε < δ.r₀
  widths : ∀ j, Width δ (P₀ j) (𝓜 j) β ε

structure Ready (ν : Normal) (δ : Data N) (Γ : Set (E N)) (U : Family N)
    (P₀ : Feet N l) (𝓜 : Fin l → Cylinder) (β : Field N) (ε h : ℝ) : Prop
    extends Range ν δ Γ U P₀ 𝓜 β ε where
  hp : 0 < h
  fits : ∀ j, Fit δ (P₀ j) (𝓜 j) β ε h
  tight : ∀ j, Fit δ (P₀ j) (𝓜 j) β (ε/2) h

lemma choose_width (A : Assembly ν δ Γ U P₀ 𝓜 β) :
    ∃ ε, Range ν δ Γ U P₀ 𝓜 β ε := by
  obtain ⟨ε,hε,hl,hw⟩ := widths A
  exact ⟨ε,A,hε,hl,hw⟩

lemma Range.half (A : Range ν δ Γ U P₀ 𝓜 β ε) (j) :
    Width δ (P₀ j) (𝓜 j) β (ε/2) := by
  have hw := A.widths j
  have ht := half_lt_self A.pos
  exact ⟨hw.toLayout,hw.geom,half_pos A.pos,ht.trans A.lt,
    fun t h => hw.bounds t (h.trans ht.le),fun p h => hw.weights p (h.trans ht.le)⟩

lemma Range.ready (A : Range ν δ Γ U P₀ 𝓜 β ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Ready ν δ Γ U P₀ 𝓜 β ε h := by
  filter_upwards [self_mem_nhdsWithin,eventually_all.mpr (fun j => (A.widths j).fit),
    eventually_all.mpr (fun j => (A.half j).fit)] with h hh h₁ h₂
  exact ⟨A,hh,h₁,h₂⟩

lemma Ready.narrow (H : Ready ν δ Γ U P₀ 𝓜 β ε h)
    (hz : |(compress (𝓜 j) h p).1| ≤ 2 * Rlog h) : |p.1| < ε/2 := by
  have he := (H.tight j).inner _ hz
  rwa [expand_compact (H.tight j).valid] at he

lemma Ready.located (H : Ready ν δ Γ U P₀ 𝓜 β ε h)
    (hz : |p.1| ≤ 2 * Rlog h) :
    place (𝓜 j) (tube δ (P₀ j)) h p ∈ strip δ Γ (ε/2) :=
  ⟨_,(H.sector j).contained ⟨p.2,rfl⟩,_,abs_le.mp ((H.tight j).inner p hz).le,rfl⟩


end Corner.PacketLift
