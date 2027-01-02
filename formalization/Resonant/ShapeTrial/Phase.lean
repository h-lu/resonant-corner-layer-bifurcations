module
public import Resonant.ShapeTrial.Unit

@[expose] public noncomputable section
namespace Corner.ShapeTrial
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeAmp ShapeFlow ShapePencil
open ShapeODE (Profile Sector Growing)
open Ripple (Limited radial radial_ground)
open ShapeZone (step momentum)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {S : Scale}
  {a b h t x z r s c C ρ ε δ k : ℝ} {l m n j i : ℕ} {p : Plane}
  {F G U V : Profile} {m₀ : ℤ} {B : ShapeStrip.Block v P}
  {A : Terms} {e : Energy} {Z : Entries} {W : Powers}
  {L : ShapeAmp.Action} {i₀ j₀ : Axis} {α β : ℂ} {f g w u : Wave}
variable {D : Slab I} {q : Window D} {X Y : Window D → Wave} {d r₀ : Window D → ℂ}
variable {D₀ : Slab (interior B.K)} {X₀ : Window D₀ → Wave}

lemma mode_unit (hv : Calibrated v) (q : Window D) :
    bracket (q.mode (Ripple.ground v)) (q.mode (Ripple.ground v)) = 1 := by
  rw [mode_bracket,TransportFlow.ground_norm hv]

lemma wave_rapid (H : ShapeFlow.Series v I W A e) (n : ℕ) (q : Window D) :
    rapidWave (wave A n q) := q.mode_rapid ((amp H.amp n).rapid q)

lemma overlap (hv : Calibrated v) (H : ShapeFlow.Series v I W A e) (n : ℕ) (q : Window D) :
    (bracket (q.mode (Ripple.ground v)) (wave A n q)).im = 0 := by
  rw [wave,mode_bracket,partialWave,(Truncated.bracket_linear (Ripple.ground_ok hv)).eval
    (F := fun i => A i q.p) (fun i => (H.amp i).rapid q.hp)]
  simp [Triangular.eval,← Complex.ofReal_pow,H.overlap _ q.hp]

lemma bounded (hx : Bundle X) : ∃ C > 0, ∀ q : Window D, waveNorm (q.mode (X q)) ≤ C := by
  obtain ⟨C,hC,h⟩ := hx.norm
  have hp := Meridian.positive
  refine ⟨C / Real.sqrt period,by positivity,fun q => ?_⟩
  rw [Window.mode,ShapeFrame.spin_norm,(Meridian.read (Meridian.mem (hx.rapid q))).normalized]
  exact div_le_div_of_nonneg_right (h q) (Real.sqrt_nonneg _)

lemma near (H : ShapeFlow.Series v I W A e) (n : ℕ) :
    ∃ C > 0, ∀ q : Window D, waveNorm (wave A (n+1) q - q.mode (Ripple.ground v)) ≤ C*q.t := by
  have h := amp (D := D) (A := fun i => A (i+1)) (fun i => H.amp _) n
  obtain ⟨C,hC,he⟩ := bounded h
  refine ⟨C,hC,fun q => ?_⟩
  have hr := q.mode_rapid (h.rapid q)
  rw [wave,partialWave,Triangular.tail,H.ground,q.add,add_sub_cancel_left,q.scale]
  change waveNorm ((q.t:ℂ) • q.mode (partialWave (fun i => A (i+1)) n q)) ≤ _
  rw [Trial.wave_smul hr,Complex.norm_real,Real.norm_of_nonneg q.t_pos.le,mul_comm C]
  exact mul_le_mul_of_nonneg_left (he q) q.t_pos.le

lemma orientation (hv : Calibrated v) (H : ShapeFlow.Series v I W A e) (n : ℕ) (q : Window D)
    (hn : waveNorm (wave A n q - q.mode (Ripple.ground v)) ≤ 1/8) :
    bracket (q.mode (Ripple.ground v)) (wave A n q) =
      (‖bracket (q.mode (Ripple.ground v)) (wave A n q)‖:ℂ) := by
  let b := bracket (q.mode (Ripple.ground v)) (wave A n q)
  have hg := q.mode_rapid (Ripple.ground_ok hv)
  have hf := wave_rapid H n q
  have hu := mode_unit hv q
  have h₁ := Quartic.norm_bound hg (sub_rapid hf hg)
  rw [Quartic.bracket_sub hg hf hg,hu,Corner.Orientation.unit_norm hg hu,one_mul] at h₁
  have h₂ : |b.re - 1| ≤ 1/8 := by
    simpa [b] using (Complex.abs_re_le_norm _).trans (h₁.trans hn)
  have hp : 0 ≤ b.re := by linarith [abs_le.mp h₂]
  have he : (b.re:ℂ) = b := by
    apply Complex.ext
    · rfl
    exact (overlap hv H n q).symm
  change b = (‖b‖:ℂ)
  rw [← he,Complex.norm_real,Real.norm_of_nonneg hp]

end Corner.ShapeTrial
