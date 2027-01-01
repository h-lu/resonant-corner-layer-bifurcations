module
public import Resonant.ShapeRemainder.Family

@[expose] public noncomputable section
namespace Corner.ShapeRemainder
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip Away Mixed JetPull ShapeZone
open ShapeBox (Hub)
open ShapeCount (Ready)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ D : ℝ} {l m n j i : ℕ}
  {B : Block v P} {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
  {Z : ShapePencil.Entries} {U : ShapeAmp.Terms} {E : ShapeAmp.Energy}
  {w : ι → Hub} {w₀ : ℕ × ι → Hub} {b₀ : Bool}

open ShapeOrbit (moving observe)

lemma partial_control (J : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (H : Ready B K S γ C ε) (ha : ∀ i, ShapeAmp.Amp (interior B.K) (U i)) :
    Controlled (orders R) (fun _ => (0:Hub)) (fun i => observe (approx U d R N i)) := by
  intro w hw n
  let p := fun i : ℕ × ι => base (d i.2) (R.h i.2) (N i.2)
  have he : ∀ᶠ i in (orders R).l, (p i,w i) ∈ box K v γ :=
    member (core_up J) hk hi H hw
  have hc : Cost (orders R) false p :=
    in_compact (region_compact H.compact) (he.mono fun _ h => h.1.1)
  let f := fun j => moving U (ShapeSelect.length j)
  have hf : ∀ j r, r ∈ box K v γ → ContDiffAt ℝ ∞ (f j) r :=
    fun j r hr => ShapeOrbit.moving_at ha isOpen_interior _ r ⟨H.inside hr.2,trivial⟩
  have ht := family_path (σ := p) (a₀ := w) (box_compact H.compact) hf he hc
    (hw.control (Cost.const (orders R) (0:Hub))) n
  have h : (fun (i : ℕ × ι) y => f i.1 (p i,y)) = fun i => observe (approx U d R N i) := rfl
  rw [h] at ht
  exact ht

end Corner.ShapeRemainder
