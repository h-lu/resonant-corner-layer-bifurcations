module
public import Resonant.Passage.Limit
@[expose] public noncomputable section
namespace Corner.Passage
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Crossing
variable {N : ℕ} {d : Data N} {D : Set (E N)} {v : Normal} {U : Family N}
  {x y : E N} {ψ f : Field N} {χ : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ : ℝ}
open Annulus FiniteMean
variable {p : Pulses N} {ρ d₀ J₂ : ℝ} {χ₁ χ₂ : Line} {Y : Set (Field N)} {V : Family N}

theorem centered (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hne : D.Nonempty) (hu : Reference v d D U) (hm : Isolated d U H L γ 2)
    (hy : Corner.Near d d.p Y) (hr : ρ ∈ Ioo 0 d.r₀)
    (ht : PulseTests v χ₁ χ₂ d₀ J₂) (hV : Baseline v d D V) :
    ∃ a > 0, (CompressedEstimate v d D U → AlphaRange v d D a) ∧
    ∃ I₀ : ℕ → ℕ, StrictMono I₀ ∧ ∃ l Ψ, Start d U (H ∘ I₀) l Ψ L γ ∧
      RateLimit d U (H ∘ I₀) Ψ a ∧
    ∃ A : Frame d D ρ, ∀ᶠ J in atTop, ∀ Q, Feasible d V J Q →
      ∃ I, StrictMono I ∧
        let p := familyAt A (H ∘ I₀) J L χ₁ χ₂ Ψ I
        p.H = H ∘ (I₀ ∘ I) ∧ RateLimit d U p.H p.Ψ a ∧
        Built d D U γ ρ Y p ∧ ∃ A₀ W, History v d D V p A₀ W ∧
          ∀ i, Q i (prefixMap p i) (W i) (I i) := by
  obtain ⟨_,_,hs⟩ := starting hm
  obtain ⟨a,ha,I₀,hI₀,hq,hlm,hrg⟩ := select_speed hv hd hl hne hu hs
  obtain ⟨A,hA⟩ := FiniteMean.select hv hd hl hu hq hy hr ht hV
  refine ⟨a,ha,hrg,I₀,hI₀,_,_,hq,hlm,A,?_⟩
  filter_upwards [hA] with J hJ Q hQ
  obtain ⟨I,hI,hb⟩ := hJ Q hQ
  exact ⟨I,hI,rfl,Tendsto.comp hlm hI.tendsto_atTop,hb⟩


end Corner.Passage
