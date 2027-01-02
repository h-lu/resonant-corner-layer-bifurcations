module
public import Resonant.ShapeRemainder.Control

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

def actual (B : Block v P) (d : ι → ℝ) (R : Regime ι) (N M : ι → ℕ)
    (i : ι) (y : Plane) :=
  demodulate (N i) (ShapeFrame.waves B (d i*Real.exp y.2) (R.h i*Real.exp y.1) (N i) (M i))

lemma actual_rapid (B : Block v P) (d : ι → ℝ) (R : Regime ι) (N M : ι → ℕ)
    (i : ι) (y : Plane) : rapidWave (actual B d R N M i y) :=
  WaveBounds.demod_rapid (ShapeFrame.chosen_rapid ..) _

lemma actual_path (hn : Cost R false (fun i => (N i:ℝ)))
    (hu : Mixed.Path R w b₀ n (flight B d R N M)) (ha : Cost R false w) :
    Mixed.Path R w b₀ n (fun i => observe (actual B d R N M i)) := by
  have hw := (JetPull.identity ha n).clm (ContinuousLinearMap.snd ℝ Plane Orbit.Param)
  have hx := (hw.clm (ContinuousLinearMap.fst ℝ Plane ℝ)).clm (ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine (ContourJets.cmul (phase_path ((Run.fixed (frequency_cost hn true)).mul hx))
    (ShapeZone.isometry (fun i => modulate (N i) true) hu)).congr ?_
  filter_upwards with i
  filter_upwards with y
  rw [observe,actual,← tint_true]
  exact modulate_act (ShapeFrame.chosen_rapid ..) .. 

theorem actual_control (J : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (H : Ready B K S γ C ε) :
    Controlled R (fun _ => (0:Hub)) (fun i => observe (actual B d R N M i)) := by
  intro w hw n
  have hu := J.control hk hi H (ShapeSelect.leading H) w hw n
  exact actual_path ((J.zone (hi.trans interior_subset) H.ground.pos).cost_n H)
    hu (hw.control (Cost.const R 0))

def error (B : Block v P) (U : ShapeAmp.Terms) (d : ι → ℝ) (R : Regime ι)
    (N M : ι → ℕ) (i : ℕ × ι) (y : Plane) :=
  actual B d R N M i.2 y - approx U d R N i y

lemma approx_at (U : ShapeAmp.Terms) (d : ι → ℝ) (R : Regime ι)
    (N : ι → ℕ) (i : ℕ × ι) (y : Plane) :
    approx U d R N i y = ShapeTrial.poly U (ShapeSelect.length i.1)
      (d i.2*Real.exp y.2) (R.h i.2*Real.exp y.1) (N i.2) :=
  ShapeOrbit.poly_eq ..

end Corner.ShapeRemainder
