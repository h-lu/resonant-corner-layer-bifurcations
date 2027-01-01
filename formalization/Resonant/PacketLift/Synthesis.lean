module
public import Resonant.PacketLift.Glue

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


def values (u : Packet l) (j : Fin l) (p : Slot) :=
  evaluatePacket u j p.1 p.2.1 p.2.2

def mask (M : Cylinder) (h : ℝ) (p : Slot) := M.cutoff (2*p.1/Rlog h)

def cut (𝓜 : Fin l → Cylinder) (h : ℝ) (u : Packet l) (j : Fin l) (p : Slot) :=
  mask (𝓜 j) h p * values u j p

lemma harmonic (m : ℤ) (φ : ℝ) : phase (m*φ) = Meridian.harm m φ := by
  rw [phase,Meridian.harm,fourier_coe_apply]
  congr 1
  rw [eq_div_iff Meridian.period_ne]
  unfold period
  push_cast
  ring

lemma synth_smooth (hu : RealPacket 𝓜 u) (j) : ContDiff ℝ ∞ (CylinderOp.synthesis u j) := by
  have he := funext (CylinderOp.expansion hu j (fun _ h => Packets.off (hu j).1 h))
  rw [he]
  apply ContDiff.sum
  intro m _
  have hh := (Meridian.harm_smooth m).comp (show ContDiff ℝ ∞ (fun p : Slot => p.2.2) from contDiff_snd.snd)
  simp_rw [harmonic]
  exact hh.mul ((Packets.rapid hu j m).1.comp (f := CylinderOp.pairOf)
    (contDiff_fst.prodMk contDiff_snd.fst))

lemma values_smooth (hu : RealPacket 𝓜 u) (j) : ContDiff ℝ ∞ (values u j) := by
  have ht := Complex.reCLM.contDiff.comp (synth_smooth hu j)
  exact ht

lemma values_per (hu : RealPacket 𝓜 u) (j z) : Repeat (fun x => values u j (z,x)) := by
  constructor
  · intro φ x
    unfold values evaluatePacket
    refine congrArg Complex.re (tsum_congr fun m => ?_)
    dsimp only
    rw [(Packets.rapid hu j m).2.1 z x]
  · intro x φ
    unfold values evaluatePacket
    refine congrArg Complex.re (tsum_congr fun m => ?_)
    dsimp only
    rw [harmonic,harmonic,Meridian.harm_periodic m φ]

lemma values_dummy (hu : RealPacket 𝓜 u) (ht : (𝓜 j).toroidal = false) (z x φ) :
    values u j (z,x,φ) = values u j (z,x,0) := by
  unfold values evaluatePacket
  refine congrArg Complex.re (tsum_congr fun m => ?_)
  by_cases he : m = 0
  · simp [he]
  · simp [((hu j).2 m).2.2 ht he]

lemma mask_smooth (hm : Strip.Frame M) (h) : ContDiff ℝ ∞ (mask M h) :=
  hm.cut.2.1.comp ((contDiff_const.mul contDiff_fst).div_const _)

lemma mask_off (hd : Strip.Valid M h) (hp : Rlog h ≤ |p.1|) : mask M h p = 0 :=
  ModelTail.gate_off (p := CylinderOp.pairOf p) hd (c := 2)
    (mul_le_mul_of_nonneg_left hp (by norm_num)) (by norm_num)

theorem waveform (hu : RealPacket 𝓜 u) (hd : Strip.Valid (𝓜 j) h) :
    Waveform (𝓜 j) h (cut 𝓜 h u j) := by
  refine ⟨(mask_smooth hd.toFrame h).mul (values_smooth hu j),?_,?_,?_⟩
  · intro z
    exact ⟨fun φ x => congrArg (mask (𝓜 j) h (z,x,φ) * ·) ((values_per hu j z).1 φ x),
      fun x φ => congrArg (mask (𝓜 j) h (z,x,φ) * ·) ((values_per hu j z).2 x φ)⟩
  · intro ht z x φ
    rw [cut,cut,values_dummy hu ht]
    rfl
  · intro p hp
    rw [cut,mask_off hd hp,zero_mul]


end Corner.PacketLift
