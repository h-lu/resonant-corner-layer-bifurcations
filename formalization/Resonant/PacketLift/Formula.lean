module
public import Resonant.PacketLift.Range

@[expose] public noncomputable section
namespace Corner.PacketLift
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


structure Waveform (M : Cylinder) (h : ℝ) (F : Slot → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  per : ∀ z, Repeat (fun x => F (z,x))
  dummy : M.toroidal = false → ∀ z x φ, F (z,x,φ) = F (z,x,0)
  off : ∀ p, Rlog h ≤ |p.1| → F p = 0

def formula (M : Cylinder) (h : ℝ) (F : Slot → ℝ) (p : Slot) :=
  F (compress M h p) / M.U p.1 p.2.1

lemma Waveform.regular (hf : Waveform M h W₁) (H : Fit δ Y M β ε h) (hp : |p.1| ≤ ε) :
    ContDiffAt ℝ ∞ (formula M h W₁) p := by
  have hq : ContDiffAt ℝ ∞ (compress M h) p :=
    (contDiffAt_fst.div (contDiffAt_const.mul (H.frame.sm.contDiffAt.comp p contDiffAt_snd.fst))
      (mul_pos H.valid.hp (H.frame.pos p.2.1)).ne').prodMk contDiffAt_snd
  have ht := H.frame.uc (p := (p.1,p.2.1)) (H.bounds _ hp _).1 (H.bounds _ hp _).2
  exact (hf.smooth.contDiffAt.comp p hq).div (ht.2.comp p
    (f := CylinderOp.pairOf) (contDiffAt_fst.prodMk contDiffAt_snd.fst)) ht.1.ne'

lemma Waveform.periodic (hf : Waveform M h W₁) (hm : Strip.Frame M) (t) :
    Repeat (fun x => formula M h W₁ (t,x)) := by
  constructor
  · intro φ x
    simp only [formula,compress,hm.per x,hm.up t x]
    exact congrArg (· / M.U t x) ((hf.per _).1 φ x)
  · intro x φ
    exact congrArg (· / M.U t x) ((hf.per _).2 x φ)

lemma reduce (H : Layout δ Y M) {V : JetPull.Angles → ℝ} (hv : Repeat V)
    (x φ : ℝ) : ∃ y ∈ arc, ∃ θ ∈ arc, Y x φ = Y y θ ∧ V (x,φ) = V (y,θ) := by
  have hp (t) : Function.Periodic (fun x => (Y x t,V (x,t))) period :=
    fun x => Prod.ext (H.periodic.1 t x) (hv.1 t x)
  have hq (s) : Function.Periodic (fun t => (Y s t,V (s,t))) period :=
    fun t => Prod.ext (H.periodic.2 s t) (hv.2 s t)
  obtain ⟨y,hy,he⟩ := (hp φ).exists_mem_Ico₀ Meridian.positive x
  obtain ⟨θ,hθ,hf⟩ := (hq y).exists_mem_Ico₀ Meridian.positive φ
  exact ⟨y,hy,θ,hθ,Prod.mk.inj (he.trans hf)⟩

lemma Waveform.agrees (hf : Waveform M h W₁) (H : Layout δ Y M) (he : Y x φ = Y y θ) (t) :
    formula M h W₁ (t,x,φ) = formula M h W₁ (t,y,θ) := by
  obtain ⟨s,hs,α,hα,hx,hsx⟩ := reduce H (hf.periodic H.frame t) x φ
  obtain ⟨r,hr,η,hη,hy,hry⟩ := reduce H (hf.periodic H.frame t) y θ
  obtain ⟨rfl,ha⟩ := H.unique _ hs _ hr _ hα _ hη (hx.symm.trans (he.trans hy))
  rw [hsx,hry]
  by_cases hh : M.toroidal = true
  · rw [ha hh]
  · simp only [formula,compress,hf.dummy (Bool.eq_false_iff.mpr hh)]


end Corner.PacketLift
