module
public import Resonant.PulseMixed.Spatial
public import Resonant.PulseJets.Result
public import Resonant.Inner.Wider

@[expose] public noncomputable section
namespace Corner.PulseMixed
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z₁ X₁ : ℝ → X B} {G₁ : ℝ → Field N}
open PulseLine
variable {τ : ι → ℝ} {e z₀ : ι → X B} {f₀ : ι → RealPath N}
  {δ : ι → ℝ} {u₁ : ι → Controls}
open Mixed
variable {R₀ : Regime ι} {P₁ P₂ : ι → ℝ → X B} {Λ : ι → Line}
variable {hh : Down p.H}
open PulseCoeff Up
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
variable {R₁ : Refs N} {W₁ : Jets N} {χ₁ χ₂ : Line} {b₀ : ℝ} {S : Set (Data N)}
  {r₂ : Controls} {M : Coeff N} {h₀ : ℝ}

open Control
variable (c₀ : PulseMatch.Setting v B.d p R₁ W₁)

open PulseMatch
variable {G₀ G₁ : ℕ → ℝ → Controls → Field N} {m₀ : ℕ}


include q₀ in
theorem matching (hv : Calibrated v) (hu : Reference v B.d D U) (hγ : 0 < γ)
    (hr : ρ < B.d.r₀)
    (hc : CompactReferences v (wide p B.d) (fun _ => directions p B.d)) :
    FrozenMatch v p B.d D A₀ := by
  obtain ⟨R,W,χ,χb,b,hb,hrc,hlc⟩ := hc
  have cs : Setting v B.d p R W := ⟨⟨χ,χb,b,hb⟩,hrc,hlc⟩
  obtain ⟨χ,χb,b,h₁,h₂,h₃⟩ := cs.restrict
  obtain ⟨_,_,hs,hy,hl,he⟩ := q₀.errors B.ok q₀.label hr
  refine ⟨hs,hy,fun r u h g t _ => hl r u h g t,.of_forall he,
    R,W,χ,χb,b,h₁,h₂,h₃,fun k l K _ => ⟨1,one_pos,?_⟩⟩
  simpa only [one_mul] using matched q₀ cs hv hu hγ hr k l K

def Cubes (v : Normal) (d : Data N) (D : Set (E N)) :=
  ∀ (p : Pulses N) (U : Family N) (γ ρ : ℝ) (Y : Set (Field N)),
    ρ < d.r₀ → PulseFamily d D U γ ρ Y p → Terms p →
    CompactReferences v (wide p d) (fun _ => directions p d)

lemma cubes_of_compact (hd : Geometry d)
    (hc : ∀ S, CompactData d S → ∀ Y, BoundedDirections d Y →
      CompactReferences v S (fun _ => Y)) : Cubes v d D :=
  fun _ _ _ _ _ _ hf ht => hc _ (compact_wide hd hf ht) _ (ht.bounded d)

theorem responses (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) (hne : D.Nonempty)
    (hu : Reference v d D U) (hm : Isolated d U H L γ 2)
    (hy : Corner.Near d d.p Y₀) (hr : ρ ∈ Ioo 0 d.r₀) (hc : Cubes v d D) :
    PulseReduction v d D U H L γ ρ Y₀ := by
  let B : Base N := ⟨d,hd⟩
  obtain ⟨V,a,d₀,J₂,p,A₀,W₀,J,I,hi,hH,he,q⟩ :=
    PulseCoeff.prepare (B := B) hv hl hne hu hm hy hr
  have hz := matching q hv hu hm.2.2.1 hr.2 (hc p U γ ρ Y₀ hr.2 q.built.2.1 q.terms)
  exact PulseJets.reduction q hv hne hu hm.2.2.1 hr.2 hi hH he hz

theorem prescribe (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) (hne : D.Nonempty)
    (hu : Reference v d D U) (hm : Isolated d U H L γ 2) (hc : Cubes v d D) :
    Corner.Control v d D U H L := by
  intro Y hY r hr
  exact Inner.from_pulses hv hd hl hne hu hm.2.1 hm.2.2.1 hr.2
    (responses hv hd hl hne hu hm hY hr hc)


end Corner.PulseMixed
