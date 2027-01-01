module
public import Resonant.ShapeRemainder.Actual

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
open ShapeOrbit (observe)

lemma approx_rapid (ha : ∀ i, ShapeAmp.Amp K (U i)) {y : Plane} {i : ℕ × ι}
    (hr : d i.2 * Real.exp y.2 ∈ K) :
    rapidWave (approx U d R N i y) := by
  rw [approx_at,ShapeTrial.poly]
  exact Truncated.rapid_eval (fun l => (ha l).rapid ⟨hr,trivial⟩) _ _

lemma local_rapid (J : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (H : Ready B K S γ C ε) (ha : ∀ i, ShapeAmp.Amp (interior B.K) (U i))
    (hw : JetPull.Near (orders R) (fun _ => 0) w₀) :
    ∀ᶠ i in (orders R).l, ∀ᶠ y in 𝓝 (w₀ i), rapidWave (approx U d R N i y.1) := by
  have he := (core_up J).shifted hk hi H.ground.pos (zero_of_near hw)
  filter_upwards [he.inside H] with i hi
  have hh : Continuous (fun y : Hub => d i.2 * Real.exp y.1.2) := by fun_prop
  filter_upwards [hh.continuousAt.eventually (isOpen_interior.mem_nhds
    (show d i.2 * Real.exp (w₀ i).1.2 ∈ interior B.K from hi))] with y hy
  exact approx_rapid ha hy

lemma observe_sub {V W : Plane → Wave} {y : Hub}
    (hv : rapidWave (V y.1)) (hw : rapidWave (W y.1)) :
    observe (fun p => V p - W p) y = observe V y - observe W y := by
  rw [observe,observe,observe,
    ← ((Meridian.read (Meridian.mem hv)).sub (Meridian.read (Meridian.mem hw))).val,map_sub]

theorem controlled (J : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (H : Ready B K S γ C ε) (ha : ∀ i, ShapeAmp.Amp (interior B.K) (U i)) :
    Controlled (orders R) (fun _ => (0:Hub)) (fun i => observe (error B U d R N M i)) := by
  intro w hw n
  have hu := actual_control (core_up J) hk hi H w hw n
  have hv := partial_control J hk hi H ha w hw n
  apply (hu.sub hv).congr
  filter_upwards [local_rapid J hk hi H ha hw] with i hi
  filter_upwards [hi] with y hy
  exact observe_sub (V := actual B d R N M i.2) (W := approx U d R N i)
    (actual_rapid ..) hy

end Corner.ShapeRemainder
