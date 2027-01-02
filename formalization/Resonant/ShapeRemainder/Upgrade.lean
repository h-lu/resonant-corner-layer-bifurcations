module
public import Resonant.ShapeRemainder.Slices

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

lemma distance {i : ℕ × ι} {y : Plane} (hr : rapidWave (approx U d R N i y)) :
    waveNorm (error B U d R N M i y) =
    waveNorm (ShapeTrial.approx U (ShapeSelect.length i.1)
      (d i.2*Real.exp y.2) (R.h i.2*Real.exp y.1) (N i.2) -
      ShapeFrame.waves B (d i.2*Real.exp y.2) (R.h i.2*Real.exp y.1) (N i.2) (M i.2)) := by
  rw [error,WaveGram.symm (actual_rapid ..) hr,actual,approx_at,ShapeTrial.approx,
    ← WaveBounds.same_norm (N i.2) (ShapeFrame.spin _ _ - _),WaveBounds.demod_sub,
    ShapeFrame.demod_spin]

theorem negligible (J : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (H : Ready B K S γ C ε) (hZ : ShapePeel.Expansion B Z)
    (ha : ShapeFlow.Series v (interior B.K) (ShapePencil.powers Z) U E) :
    Negligible (orders R) (fun _ => (0:Hub)) (fun i => observe (error B U d R N M i)) := by
  intro w hw
  have ht := time_zero (zero_of_near hw)
  have he := (core_up J).shifted hk hi H.ground.pos (zero_of_near hw)
  have hb := moved_both ht he H hZ ha
  apply Cost.of_le (((moved_powers ht).mul_left (Cost.const _ (127:ℝ))).mul
    (Cost.const _ (Real.sqrt period)))
  filter_upwards [hb,local_rapid J hk hi H ha.amp hw] with i hp hr
  have hf : rapidWave (error B U d R N M i (w i).1) :=
    sub_rapid (actual_rapid ..) hr.self_of_nhds
  rw [observe,LinearIsometry.norm_map]
  apply le_trans _ (Real.le_norm_self _)
  rw [← div_le_iff₀ (Real.sqrt_pos.mpr Meridian.positive),← (read (Meridian.mem hf)).normalized,
    distance hr.self_of_nhds]
  exact hp

theorem small (J : Core v I γ d R N M) (hk : IsCompact I) (hi : I ⊆ interior K)
    (H : Ready B K S γ C ε) (hZ : ShapePeel.Expansion B Z)
    (ha : ShapeFlow.Series v (interior B.K) (ShapePencil.powers Z) U E) (n : ℕ) :
    Mixed.Path (orders R) (fun _ => (0:Hub)) true n
      (fun i => observe (error B U d R N M i)) :=
  JetPull.upgrade (controlled J hk hi H ha.amp) (negligible J hk hi H hZ ha) n

end Corner.ShapeRemainder
