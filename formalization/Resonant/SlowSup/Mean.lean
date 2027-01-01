module
public import Resonant.SlowField.Regular
public import Resonant.CubicDecay.Leibniz

@[expose] public noncomputable section
namespace Corner.SlowSup
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}
open Strip
open Rungs (Ground weight_nn)
open Words (cell comm slope)
variable {I J : Axis} {F G : Strip.Field} {q s D : ℝ} {p : Plane}
open SlowEnergy (angle size speed root_pos size_nn wave_le vertical)
open SlowEnergy renaming root → tenth
open Orbit
variable {φ : Orbit.Plane → ℂ}

def UnitMask (φ : Orbit.Plane → ℂ) := Continuous φ ∧ ∀ p ∈ tile, ‖φ p‖ ≤ 1

lemma edge_bound (hx : x ∈ pane) : ‖edge x‖ ≤ 1 := by
  rw [edge,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

lemma unit_one : UnitMask 1 := ⟨continuous_const,fun _ _ => norm_one.le⟩
lemma unit_x : UnitMask coefficientX := ⟨coeffX_cont,fun _ hp => edge_bound hp.2⟩
lemma unit_z : UnitMask coefficientZ := ⟨coeffZ_cont,fun _ hp => edge_bound hp.1⟩
lemma unit_both : UnitMask (coefficientX*coefficientZ) := by
  refine ⟨coeffX_cont.mul coeffZ_cont,fun p hp => ?_⟩
  rw [Pi.mul_apply,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (unit_x.2 p hp)).trans (unit_z.2 p hp)

lemma shifted_rep (hf : rapidWave f) (p : Orbit.Plane) :
    Rep (action (p,0) (rep f)) (Orbit.shift p f) := by
  have he := action_rep hf (p,0)
  have hh : Orbit.move (p,0) f = Orbit.shift p f := by
    funext z x
    simp only [move_apply,Orbit.shift,zero_mul,phase_zero,one_mul]
  rwa [hh] at he

lemma paired (hφ : UnitMask φ) (hf : rapidWave f) (hg : rapidWave g) (p : Orbit.Plane) :
    ‖mean φ (rep (f*g)) p.1 p.2‖ ≤ period * waveNorm f * waveNorm g := by
  have ha := shifted_rep hf p
  have hb := shifted_rep hg p
  let G := fun q : Orbit.Plane => ‖Orbit.shift p f q.1 q.2‖ * ‖Orbit.shift p g q.1 q.2‖
  have hi : Integrable G meridianMeasure := by
    simpa only [G,Function.uncurry,Meridian.prod,norm_mul,norm_star] using
      (prod_int ha.mem hb.mem).norm
  have hh : Integrable G tileMeasure := by
    rw [← tile_restrict]
    exact hi.restrict
  rw [mean_apply hφ.1 (mul_rapid hf hg)]
  refine (norm_integral_le_of_norm_le hh ?_).trans ?_
  · filter_upwards [tile_ae] with q hq
    simp only [Pi.mul_apply,norm_mul]
    exact mul_le_of_le_one_left (by positivity) (hφ.2 _ hq)
  rw [← tile_restrict]
  refine (setIntegral_le_integral hi (ae_of_all _ fun _ => mul_nonneg (norm_nonneg _)
    (norm_nonneg _))).trans ((GraphBounds.volume_bound ha hb).trans_eq ?_)
  rw [LinearIsometry.norm_map,LinearIsometry.norm_map,
    (read (Meridian.mem hf)).normalized,(read (Meridian.mem hg)).normalized]
  have ht := Real.sqrt_pos.mpr Meridian.positive
  field_simp
  rw [Real.sq_sqrt Meridian.positive.le]

lemma mean_add (hf : rapidWave f) (hg : rapidWave g) (φ : Orbit.Plane → ℂ) (p : Orbit.Plane) :
    mean φ (rep (f+g)) p.1 p.2 = mean φ (rep f) p.1 p.2 + mean φ (rep g) p.1 p.2 := by
  rw [rep_add hf hg]
  change localTest φ (action (p,0) (_+_)) = _
  rw [map_add,map_add]
  rfl

end Corner.SlowSup
