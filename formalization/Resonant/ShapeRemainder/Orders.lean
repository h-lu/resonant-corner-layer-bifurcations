module
public import Resonant.ShapeOrbit.Series
public import Resonant.WaveBounds.Orders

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
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {G : ℕ → X → Y} {W : Set X} {σ : ℕ × ι → X}

lemma compact_path (hs : IsCompact W) (hg : ∀ j x, x ∈ W → ContDiffAt ℝ ∞ (G j) x)
    (ha : ∀ᶠ i in (orders R).l, σ i ∈ W) (n : ℕ) :
    Path (orders R) σ false n (fun i => G i.1) := by
  apply Run.of_iterated (ha.mono fun i hi => hg i.1 _ hi)
  intro k _
  apply Cost.of_le (Isolate.inv (orders R))
  apply eventually_orders.mpr
  filter_upwards [eventually_orders.mp ha] with j hj
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ k (G j)) (fun x hx =>
    ((hg j _ hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
  have ht : Tendsto (fun i => C * R.h i) R.l (𝓝 0) := by simpa using R.zero.const_mul C
  filter_upwards [hj,R.pos,ht.eventually (ge_mem_nhds one_pos)] with i hi hp hh
  apply (hC _ hi).trans
  change C ≤ ‖(R.h i)⁻¹‖
  rw [Real.norm_of_nonneg (by positivity),← one_div,le_div_iff₀ hp]
  exact hh

omit [NormedSpace ℝ X] in
lemma in_compact (hs : IsCompact W) {σ : ι → X} (ha : ∀ᶠ i in R.l, σ i ∈ W) :
    Cost R false σ := by
  obtain ⟨C,hC⟩ := hs.isBounded.exists_norm_le
  exact Cost.of_le (Rate.const _ (abs_nonneg C)) (ha.mono fun _ hi =>
    (hC _ hi).trans (le_abs_self _))

end

def up {X : Type} (f : ι → X) : ℕ × ι → X := fun i => f i.2

lemma raise {p : ι → Prop} (hp : ∀ᶠ i in R.l, p i) :
    ∀ᶠ i in (orders R).l, p i.2 := eventually_orders.mpr (Eventually.of_forall fun _ => hp)

lemma core_up (J : Core v I γ d R N M) :
    Core v I γ (up d) (orders R) (up N) (up M) :=
  ⟨raise J.shape,raise J.bound,raise J.high⟩

lemma zone_up (J : Zone v K γ d R N M) :
    Zone v K γ (up d) (orders R) (up N) (up M) :=
  ⟨raise J.shape,raise J.bound,raise J.high⟩

end Corner.ShapeRemainder
