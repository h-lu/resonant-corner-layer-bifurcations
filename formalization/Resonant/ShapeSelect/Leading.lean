module
public import Resonant.ShapeSelect.Both
public import Resonant.ShapeZone.Recenter

@[expose] public noncomputable section
namespace Corner.ShapeSelect
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip GroundBand Rayleigh ShapePair Rungs
open Passage (ix)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ A D F : ℝ} {l m n j i : ℕ}
  {u f w e g ξ : Wave} {B : Block v P} {G : Axis → Wave}
  {Q : Problem S} {R : Resolution Q} {L : Levels}
open ShapeZone (Zone step)
open ShapeCount (Ready)
variable {ι : Type} {T : Away.Regime ι} {d : ι → ℝ} {N O : ι → ℕ}
  {Z : ShapePencil.Entries} {U : ShapeAmp.Terms} {E : ShapeAmp.Energy}

lemma near (H : Ready B K S γ C ε) (J : Zone v K γ d T N O)
    (ha : ShapeFlow.Series v (interior B.K) (ShapePencil.powers Z) U E) (j : ℕ) :
    ∃ L > 0, ∀ᶠ i in T.l,
      waveNorm (ShapeFrame.seed v (N i) - ShapeTrial.approx U (j+1) (d i) (T.h i) (N i))
        ≤ L*step (d i) (N i) ∧ rapidWave (ShapeTrial.approx U (j+1) (d i) (T.h i) (N i)) := by
  obtain ⟨L,hL,hl⟩ := ShapeTrial.near (D := ShapeTrial.slab H) ha j
  refine ⟨L,hL,?_⟩
  filter_upwards [ShapeTrial.windows H J] with i hi
  obtain ⟨q,hρ,hh,hn⟩ := hi
  rw [← hρ,← hh,← hn]
  have hr := ShapeTrial.wave_rapid ha (j+1) q
  exact ⟨(WaveGram.symm (ShapeFrame.seed_rapid B.cal q.n) hr).trans_le (hl q),hr⟩

theorem leading (H : Ready B K S γ C ε) : ShapeZone.Leading B K γ := by
  obtain ⟨Z,U,E,hZ,ha⟩ := ShapePeel.series B
  intro ι d T N O J
  obtain ⟨L,hL,hl⟩ := near H J ha 14
  have ht : Tendsto (fun i => L*step (d i) (N i) + 127*T.h i^1) T.l (𝓝 0) := by
    simpa only [mul_zero,zero_pow (by decide : 1 ≠ 0),add_zero] using
      (((J.step_zero H).const_mul L).add ((T.zero.pow 1).const_mul 127))
  apply squeeze_zero' (Eventually.of_forall fun _ => Quartic.wave_nonneg _) _ ht
  filter_upwards [hl,both H J hZ ha (show 0 < 1 by decide),J.pair H] with i hi hb hu
  have he := Trial.wave_add (sub_rapid (ShapeFrame.seed_rapid B.cal (N i)) hi.2)
    (sub_rapid hi.2 hu.1.1)
  rw [sub_add_sub_cancel] at he
  exact he.trans (add_le_add hi.1 hb.2)

theorem splitting_order (H : Ready B K S γ C ε) (J : Zone v K γ d T N O)
    (hj : 0 < j) : ∀ᶠ i in T.l,
    |B.levels (d i) (T.h i) (N i) (O i) true - B.levels (d i) (T.h i) (N i) (O i) false|
      ≤ 2*T.h i^j := by
  obtain ⟨_,_,_,hz,ha⟩ := ShapePeel.series B
  exact (both H J hz ha hj).mono fun _ hi => hi.1

end Corner.ShapeSelect
