module
public import Resonant.ExtractWave.Window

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

def extract (M : Cylinder) (X : Slot → E N) (h : ℝ) (f : Field N) (p : Slot) :=
  mask M h p * (Strip.valU M h (CylinderOp.pairOf p) * f (place M X h p))

def profile (δ : Data N) (P₀ : Feet N l) (𝓜 : Fin l → Cylinder) (h : ℝ)
    (f : Field N) (j : Fin l) :=
  extract (𝓜 j) (tube δ (P₀ j)) h f

lemma off (hd : Strip.Valid M h) (hp : Rlog h ≤ |p.1|) :
    extract M X₀ h f₀ p = 0 := by rw [extract,mask_off hd hp,zero_mul]

lemma compressed (hd : Strip.Valid M h) :
    extract M X₀ h f₀ (compress M h p) =
    mask M h (compress M h p) * (M.U p.1 p.2.1 * f₀ (X₀ p)) := by
  change mask M h _ * (M.U (CylinderOp.scalePoint M h (compress M h p)).1 p.2.1 *
    f₀ (X₀ (CylinderOp.scalePoint M h (compress M h p)))) = _
  rw [expand_compact hd]

lemma Window.transform (H : Window ν δ Γ U P₀ 𝓜 β ε a h) (hf : Supported δ Γ a h f₀) :
    Transform δ Γ P₀ 𝓜 ε h f₀ (profile δ P₀ 𝓜 h f₀) := by
  refine ⟨hf.1.continuous.continuousOn,?_,fun j _ hp => off (H.fits j).valid hp,?_⟩
  · exact fun _ _ hx => by
      by_contra he
      exact hx (strip_sub H.small (hf.2 (subset_tsupport _ he)))
  intro j p hp
  have hd := (H.fits j).valid
  rw [profile,compressed hd]
  by_cases hv : f₀ (tube δ (P₀ j) p) = 0
  · rw [hv,mul_zero,mul_zero]
  have hs : mask (𝓜 j) h (compress (𝓜 j) h p) = 1 := by
    apply ModelTail.gate_full (p := CylinderOp.pairOf (compress (𝓜 j) h p))
      (H.fits j).model hd.log (c := 2) (by norm_num)
    rw [inv_mul_eq_div]
    exact H.inside hf j hp hv
  rw [hs,one_mul]

lemma Window.thin (H : Window ν δ Γ U P₀ 𝓜 β ε a h) (hf : Supported δ Γ a h f₀)
    (j : Fin l) : Azimuthal.Thin h (profile δ P₀ 𝓜 h f₀ j) := by
  intro p hp
  have hd := (H.fits j).valid
  by_cases ho : Rlog h ≤ |p.1|
  · exact off hd ho
  have hb : |p.1| ≤ 2*Rlog h := by linarith [hd.log]
  have hz : f₀ (place (𝓜 j) (tube δ (P₀ j)) h p) = 0 := by
    by_contra he
    have hh := H.inside hf j ((H.fits j).inner p hb) he
    rw [compact_expand hd] at hh
    exact hp.not_ge hh
  rw [Transform.scaled (H.fits j) (H.transform hf) hb,hz,mul_zero]

end Corner.ExtractWave
