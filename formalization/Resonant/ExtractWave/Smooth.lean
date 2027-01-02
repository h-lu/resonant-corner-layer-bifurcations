module
public import Resonant.ExtractWave.Chart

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

lemma smooth_point (hd : Strip.Frame M) (h : ℝ) :
    ContDiff ℝ ∞ (CylinderOp.scalePoint M h) :=
  ((contDiff_const.mul (hd.sm.comp contDiff_snd.fst)).mul contDiff_fst).prodMk contDiff_snd

lemma smooth (H : Fit δ Y M β ε h) (hf : ContDiff ℝ ∞ f₀) :
    ContDiff ℝ ∞ (extract M (tube δ Y) h f₀) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : |p.1| ≤ 2*Rlog h
  · have hu := H.valid.valU_smooth (p := CylinderOp.pairOf p) hp
    have hx := hf.comp (H.smooth.comp (smooth_point H.frame h))
    exact (mask_smooth H.frame h).contDiffAt.mul
      ((hu.comp p (contDiffAt_fst.prodMk contDiffAt_snd.fst)).mul hx.contDiffAt)
  · have ho : Rlog h < |p.1| := by linarith [H.valid.log]
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst.abs.eventually (lt_mem_nhds ho))]
      with q hq using off H.valid hq.le

lemma periodic (H : Layout δ Y M) (h : ℝ) (f : Field N) (z : ℝ) :
    Repeat (fun q => extract M (tube δ Y) h f (z,q)) := by
  constructor
  · intro t x
    have he : Y (x+period) t = Y x t := H.periodic.1 t x
    simp only [extract,mask,Strip.valU,place,tube,CylinderOp.scalePoint,CylinderOp.pairOf,
      Strip.radius,H.frame.per x,H.frame.up _ x,he]
  · intro x t
    have he : Y x (t+period) = Y x t := H.periodic.2 x t
    simp only [extract,mask,Strip.valU,place,tube,CylinderOp.scalePoint,CylinderOp.pairOf,
      Strip.radius,he]

lemma wave (H : Fit δ Y M β ε h) (hf : ContDiff ℝ ∞ f₀) :
    Waveform M h (extract M (tube δ Y) h f₀) := by
  refine ⟨smooth H hf,periodic H.toLayout h f₀,?_,fun _ hp => off H.valid hp⟩
  intro ht z x t
  simp only [extract,mask,Strip.valU,place,tube,CylinderOp.scalePoint,CylinderOp.pairOf,
    Strip.radius,H.dummy ht x t]

end Corner.ExtractWave
