module
public import Resonant.ExtractWave.Residual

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
open Cluster LogMask
variable {B : Folds.Base N} {β₀ : Weight B} {ℓ : ι → ℝ} {Y₀ G₀ : ι → Field N}
    {x₁ : ι → E N}

theorem formula (H : Window ν B.d Γ U P₀ 𝓜 β₀.field ε a h)
    (hf : Supported B.d Γ a h f₀) (S : Meridian.Scale) (b : ℝ) (j : Fin l)
    (hp : |p.1| ≤ Rlog h / 2) :
    residual S B.d P₀ 𝓜 h b f₀ j p =
      let x := place (𝓜 j) (tube B.d (P₀ j)) h p
      Strip.valU (𝓜 j) h (pairOf p) * (β₀.field x * β₀.field x *
        (defect β₀ U h b f₀ x + miss B.d U (𝓜 j) (tube B.d (P₀ j)) h p * f₀ x)) := by
  have hx := (H.fits j).location (p := p) (by linarith [(H.fits j).valid.log])
  rw [residual,Azimuthal.output,H.full hf S b j hp,Complex.ofReal_re]
  dsimp only [OrthogonalTube.correct]
  rw [← defect_eq β₀ U H.hp b f₀ (subset_closure hx)]
  ring

def Inner (R : Regime ι) (w : ι → Slot) :=
  ∀ᶠ i in R.l, w i ∈ box (Rlog (R.h i) / 2)

lemma Inner.tube (hw : Inner R₀ w₀) : JetPull.Tube R₀ w₀ := by
  filter_upwards [hw,R₀.down.eventually Strip.log_pos] with i hi hp
  linarith [abs_le.mpr hi.1]

lemma multiplier (A : Width δ Y M β ε) (hw : Inner R₀ w₀) :
    Cost R₀ false (fun i => Strip.valU M (R₀.h i) (pairOf (w₀ i))) := by
  let q := fun i => scalePoint M (R₀.h i) (w₀ i)
  have hq : ∀ᶠ i in R₀.l, q i ∈ box ε := by
    filter_upwards [R₀.down.eventually A.fit,hw,hw.tube] with i hi hi' ht
    exact ⟨abs_le.mp (hi.inner _ ht).le,hi'.2⟩
  have hr : ∀ p ∈ box ε, ContDiffAt ℝ ∞ (fun p : Slot => M.U p.1 p.2.1) p := by
    intro p hp
    obtain ⟨hb,hc⟩ := A.bounds p.1 (abs_le.mpr hp.1) p.2.1
    exact (A.frame.uc (p := (p.1,p.2.1)) hb hc).2.comp p
      (f := CylinderOp.pairOf) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  exact (JetPull.compact (compact_box ε) hr hq 0).val

end Corner.ExtractWave
