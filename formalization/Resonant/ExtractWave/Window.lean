module
public import Resonant.ReverseWaves.Small
public import Resonant.LogMask.Localized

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

structure Window (ν : Normal) (δ : Data N) (Γ : Set (E N)) (U : Family N)
    (P₀ : Feet N l) (𝓜 : Fin l → Cylinder) (β : Field N) (ε a h : ℝ) : Prop
    extends Ready ν δ Γ U P₀ 𝓜 β ε h where
  ap : 0 < a
  low : ∀ j x, 4*a < (𝓜 j).a x
  small : a * h * Rlog h < ε

lemma windows (A : Assembly ν δ Γ U P₀ 𝓜 β) :
    ∃ ε, ∃ a > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Window ν δ Γ U P₀ 𝓜 β ε a h := by
  obtain ⟨ε,H⟩ := choose_width A
  obtain ⟨a,ha,hl⟩ := minscale A
  refine ⟨ε,a,ha,?_⟩
  filter_upwards [H.ready, (LogTail.shrink a).eventually (gt_mem_nhds H.pos)]
    with h hh ht using ⟨hh,ha,hl,ht⟩

def Supported (δ : Data N) (Γ : Set (E N)) (a h : ℝ) (u : Field N) :=
  ContDiff ℝ ∞ u ∧ tsupport u ⊆ strip δ Γ (a*h*Rlog h)

lemma Window.small_coord (H : Window ν δ Γ U P₀ 𝓜 β ε a h)
    (hf : Supported δ Γ a h f₀) (j : Fin l) (hp : |p.1| < ε)
    (hv : f₀ (tube δ (P₀ j) p) ≠ 0) : |p.1| ≤ a * h * Rlog h := by
  obtain ⟨T⟩ := Outside.collar H.geometry
  have he := T.inverse _ ((H.sector j).mem p.2.1 p.2.2) p.1 (hp.trans (H.lt.trans T.radius))
  have hb := (strip_coord T H.label (H.small.trans H.lt)
    (hf.2 (subset_tsupport _ hv))).2.2
  rwa [tube,he.1] at hb

lemma Window.inside (H : Window ν δ Γ U P₀ 𝓜 β ε a h)
    (hf : Supported δ Γ a h f₀) (j : Fin l) (hp : |p.1| < ε)
    (hv : f₀ (tube δ (P₀ j) p) ≠ 0) :
    |(compress (𝓜 j) h p).1| ≤ Rlog h/2 := by
  have hd := (H.fits j).valid
  have hm : 2 * a ≤ (𝓜 j).a p.2.1 := by linarith [H.ap,H.low j p.2.1]
  change |p.1 / (h * (𝓜 j).a p.2.1)| ≤ _
  rw [abs_div,abs_of_pos (mul_pos H.hp (hd.pos _)),div_le_iff₀ (mul_pos H.hp (hd.pos _))]
  refine (H.small_coord hf j hp hv).trans ?_
  calc
    _ = Rlog h / 2 * (h * (2 * a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm H.hp.le)
      (half_pos hd.log).le

end Corner.ExtractWave
