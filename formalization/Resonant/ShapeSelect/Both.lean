module
public import Resonant.ShapeSelect.Rates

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

lemma input (H : Ready B K S γ C ε) (J : Zone v K γ d T N O)
    (hZ : ShapePeel.Expansion B Z)
    (ha : ShapeFlow.Series v (interior B.K) (ShapePencil.powers Z) U E) (j : ℕ) :
    ∃ c > 0, ∃ F > 0, ∀ᶠ i in T.l, ShapeTrial.Quality B S (d i) (T.h i) (N i)
      (ShapeTrial.approx U (length j) (d i) (T.h i) (N i)) c F (step (d i) (N i)^length j) := by
  exact ShapeTrial.along H J hZ ha (3*j+10)

lemma bounds (H : Ready B K S γ C ε) (J : Zone v K γ d T N O)
    (hc : 0 < c) (hF : 0 < F) (hj : 0 < j) :
    ∃ A, coefficient S γ C + 2*F ≤ A ∧ ∀ᶠ i in T.l,
      Space (d i) (T.h i) γ A (N i) ∧ width A (T.h i) ≤ 1 ∧ T.h i^j ≤ 1/8 ∧
      c*step (d i) (N i)^length j ≤ T.h i^j ∧
      Narrow S γ (width A (T.h i)) (T.h i^j)
        (Flux.errorFactor (B.Y (d i)) * (F*step (d i) (N i)^length j)) := by
  let A := |coefficient S γ C| + 2*F
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨D,hD,hb⟩ := factor B
  have hw : Tendsto (fun i => width A (T.h i)) T.l (𝓝 0) := by
    simpa [width] using (T.zero.pow 2).const_mul (A+1)
  have ht : Tendsto (fun i => T.h i^j) T.l (𝓝 0) := by simpa [hj.ne'] using T.zero.pow j
  have hu : Tendsto (fun i => c*T.h i^3) T.l (𝓝 0) := by simpa using (T.zero.pow 3).const_mul c
  refine ⟨A,add_le_add (le_abs_self _) le_rfl,?_⟩
  filter_upwards [J.space H A,hw.eventually (ge_mem_nhds one_pos),
    ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8)),hu.eventually (ge_mem_nhds one_pos),
    small H J j,T.down.eventually (fit H.ground.pos hA hF hD S j),
    J.inside H,J.pos H,J.nonzero,T.pos] with i hs hr h₁ h₂ hd he hi hp hn hh
  obtain ⟨hf,hf'⟩ := hb _ (interior_subset hi)
  refine ⟨hs,hr,h₁,?_,he _ hf hf' _ (pow_nonneg (ShapeZone.step_pos hp hn).le _) hd⟩
  apply (mul_le_mul_of_nonneg_left hd hc.le).trans
  rw [pow_add,mul_left_comm]
  exact mul_le_of_le_one_right (pow_nonneg hh.le _) h₂

theorem both (H : Ready B K S γ C ε) (J : Zone v K γ d T N O)
    (hZ : ShapePeel.Expansion B Z)
    (ha : ShapeFlow.Series v (interior B.K) (ShapePencil.powers Z) U E) (hj : 0 < j) :
    ∀ᶠ i in T.l,
      |B.levels (d i) (T.h i) (N i) (O i) true - B.levels (d i) (T.h i) (N i) (O i) false| ≤
        2*T.h i^j ∧
      waveNorm (ShapeTrial.approx U (length j) (d i) (T.h i) (N i) -
        ShapeFrame.waves B (d i) (T.h i) (N i) (O i)) ≤ 127*T.h i^j := by
  obtain ⟨c,hc,F,hF,hf⟩ := input H J hZ ha j
  obtain ⟨A,hA,hb⟩ := bounds H J hc hF hj
  filter_upwards [hf,hb,J.point H,J.pair H,J.bound,J.nonzero,T.pos] with i hq hh ht hP hm hn hp
  obtain ⟨hs,hr,h₁,h₂,h₃⟩ := hh
  exact select ht hP.1 hP.2 hq hF hA hs hr hm hn (pow_pos hp _) h₁ h₂ h₃

end Corner.ShapeSelect
