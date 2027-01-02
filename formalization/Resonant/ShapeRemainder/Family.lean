module
public import Resonant.ShapeRemainder.Partial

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

section
variable {X Y V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Set (X × V)} {G : ℕ → X × V → Y} {σ : ℕ × ι → X} {a₀ : ℕ × ι → V}

lemma family_path (hs : IsCompact W) (hg : ∀ j x, x ∈ W → ContDiffAt ℝ ∞ (G j) x)
    (ha : ∀ᶠ i in (orders R).l, (σ i,a₀ i) ∈ W)
    (hσ : Cost (orders R) false σ) (hw : Cost (orders R) false a₀) (n : ℕ) :
    Mixed.Path (orders R) a₀ false n (fun i y => G i.1 (σ i,y)) := by
  have hx : Mixed.Path (orders R) a₀ false n (fun i y => (σ i,y)) :=
    (Run.fixed hσ).prod (JetPull.identity hw n)
  have hy := compact_path (σ := fun i => (σ i,a₀ i)) hs hg ha n
  exact JetPull.chain (G := fun i => G i.1) hy hx

end

end Corner.ShapeRemainder
