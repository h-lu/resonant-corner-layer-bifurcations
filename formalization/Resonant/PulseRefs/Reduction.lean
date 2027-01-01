module
public import Resonant.PulseRefs.Pool

@[expose] public noncomputable section
namespace Corner.PulseRefs
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Annulus PulseMatch
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {d : Data N} {x y z ν : E N} {D E' K : Set (E N)} {S Y : Set (Field N)}
  {v : Normal} {p : Pulses N} {u w : Controls} {U V F G : Family N} {φ ψ f g : Field N}
  {i j k n l m : ℕ} {a b c h r s t L γ ρ ε : ℝ} {χ χb : Line}
  {Λ : Refs N} {A : Jets N} {H : ℕ → ℝ}

def Bounds (v : Normal) (d : Data N) (p : Pulses N) :=
  ∃ Λ A χ χb b, ReferenceBounds v (wide p d) (fun _ => directions p d) Λ A χ χb b

def Construct (v : Normal) (d : Data N) (D : Set (E N)) :=
  ∀ (p : Pulses N) (U : Family N) (γ ρ : ℝ) (Y : Set (Field N)),
    ρ < d.r₀ → PulseFamily d D U γ ρ Y p → Terms p → Bounds v d p

lemma compact (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) (hr : ρ < d.r₀)
    (hf : PulseFamily d D U γ ρ Y p) (ht : Terms p) (he : Bounds v d p) :
    CompactReferences v (wide p d) (fun _ => directions p d) := by
  obtain ⟨_,_,_,_,_,he⟩ := he
  rw [data_eq] at he ⊢
  exact MeanSpec.compact hv hd (bounded hd ht) (compatible hd hl hr hf ht) he

theorem cubes (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hc : Construct v d D) : PulseMixed.Cubes v d D :=
  fun p U γ ρ Y hr hf ht => compact hv hd hl hr hf ht (hc p U γ ρ Y hr hf ht)

theorem responses (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) (hne : D.Nonempty)
    (hu : Reference v d D U) (hm : Isolated d U H L γ 2)
    (hy : Corner.Near d d.p Y) (hr : ρ ∈ Ioo 0 d.r₀) (hc : Construct v d D) :
    PulseReduction v d D U H L γ ρ Y :=
  PulseMixed.responses hv hd hl hne hu hm hy hr (cubes hv hd hl hc)

theorem prescribe (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) (hne : D.Nonempty)
    (hu : Reference v d D U) (hm : Isolated d U H L γ 2) (hc : Construct v d D) :
    Corner.Control v d D U H L :=
  PulseMixed.prescribe hv hd hl hne hu hm (cubes hv hd hl hc)


end Corner.PulseRefs
