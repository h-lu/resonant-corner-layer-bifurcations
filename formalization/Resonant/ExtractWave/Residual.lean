module
public import Resonant.ExtractWave.Smooth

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

def residual (S : Meridian.Scale) (δ : Data N) (P₀ : Feet N l) (𝓜 : Fin l → Cylinder)
    (h b : ℝ) (f : Field N) (j : Fin l) :=
  Azimuthal.output S (𝓜 j) h b (profile δ P₀ 𝓜 h f j)

lemma Window.agrees (H : Window ν δ Γ U P₀ 𝓜 β ε a h) (hf : Supported δ Γ a h f₀)
    (j : Fin l) (hp : |p.1| < Rlog h) :
    OrthogonalTube.cast (profile δ P₀ 𝓜 h f₀ j) =ᶠ[𝓝 p]
      wrap (𝓜 j) h (OrthogonalTube.cast (f₀ ∘ tube δ (P₀ j))) := by
  filter_upwards [continuous_fst.abs.continuousAt.eventually (gt_mem_nhds hp)] with q hq
  have hc : central h (pairOf q) := hq
  rw [OrthogonalTube.cast,Transform.scaled (H.fits j) (H.transform hf) hc.band,Complex.ofReal_mul]
  rfl

theorem Window.full (H : Window ν δ Γ U P₀ 𝓜 β ε a h) (hf : Supported δ Γ a h f₀)
    (S : Meridian.Scale) (b : ℝ) (j : Fin l) (hp : |p.1| ≤ Rlog h / 2) :
    CylinderOp.full S (𝓜 j) h b (OrthogonalTube.cast (profile δ P₀ 𝓜 h f₀ j)) p =
      ↑(Strip.valU (𝓜 j) h (pairOf p) *
        correct δ U β (𝓜 j) (tube δ (P₀ j)) h b f₀ p) := by
  have hd := H.fits j
  have hc : central h (pairOf p) := hp.trans_lt (half_lt_self hd.valid.log)
  rw [Complex.ofReal_mul]
  exact identify hd.model hd.valid S hc (hd.metricScaled hd.valid hc.band) hf.1.contDiffAt
    (hd.weight hc.band) (H.agrees hf j hc) (Azimuthal.rapid_slice (wave hd hf.1) _) δ U b

lemma Window.zero (H : Window ν δ Γ U P₀ 𝓜 β ε a h) (hf : Supported δ Γ a h f₀)
    (S : Meridian.Scale) (b : ℝ) (j : Fin l) :
    Azimuthal.Thin h (residual S δ P₀ 𝓜 h b f₀ j) := by
  intro p hp
  rw [residual,Azimuthal.output,Azimuthal.full_off (H.fits j).valid (H.thin hf j) S b hp,
    Complex.zero_re]

lemma Window.response (H : Window ν δ Γ U P₀ 𝓜 β ε a h) (hf : Supported δ Γ a h f₀)
    (S : Meridian.Scale) (b : ℝ) :
    ReverseWaves.Response S 𝓜 h b (profile δ P₀ 𝓜 h f₀) (residual S δ P₀ 𝓜 h b f₀) := by
  have hw (j) := wave (H.fits j) hf.1
  refine ⟨hw,fun j => Azimuthal.output_wave (H.fits j).valid (hw j) (H.thin hf j) S b,?_⟩
  intro j
  funext p
  change _ = Complex.ofReal ((CylinderOp.full S (𝓜 j) h b (OrthogonalTube.cast
    (profile δ P₀ 𝓜 h f₀ j)) p).re)
  rcases le_or_gt |p.1| (Rlog h / 2) with hp|hp
  · rw [H.full hf S b j hp,Complex.ofReal_re]
  · rw [Azimuthal.full_off (H.fits j).valid (H.thin hf j) S b hp,
      Complex.zero_re,Complex.ofReal_zero]

end Corner.ExtractWave
