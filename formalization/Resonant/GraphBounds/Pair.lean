module
public import Resonant.GraphBounds.Factor

@[expose] public noncomputable section
namespace Corner.GraphBounds
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}


lemma factor (S : Scale) (hg : rapidWave g) (hf : rapidWave f)
    (I J : Axis) (hP : Continuous P) (hb : ∀ p, |P p| ≤ C) :
    period * ‖cell P I J g f‖ ≤ C * size S g * size S f := by
  have hs := slot_rep (lifted S hg) I
  have ht := slot_rep (lifted S hf) J
  have hh := good_of_bound hP hb
  have hc := (abs_nonneg _).trans (hb 0)
  rw [cell,part,part,← show ‖(period:ℂ)‖ = period by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Meridian.positive],
    ← norm_mul,← hs.scalar (hh.rep ht)]
  refine (norm_inner_le_norm ..).trans ?_
  refine (mul_le_mul (slot_le S hg I)
    ((FlatForm.mult_bound hh hb _).trans (mul_le_mul_of_nonneg_left (slot_le S hf J) hc))
      (norm_nonneg _) (size_nn S g)).trans_eq ?_
  ring

lemma horizontal (S : Scale) (hg : rapidWave g) (hf : rapidWave f) (I J : Axis) :
    period * ‖bracket (part I g) (part J f)‖ ≤ size S g * size S f := by
  have he := factor S hg hf I J (P := 1) continuous_const
    (C := 1) (fun _ => by simp)
  rwa [cell_one,one_mul] at he

lemma coordinate (S : Scale) (hg : rapidWave g) (hf : rapidWave f) :
    period * ‖bracket g (gen .phase f)‖ ≤ size S g * size S f := by
  refine (domination hg (gen_rapid .phase hf) (lifted S hg).weight (lifted S hf).weight ?_).trans ?_
  rotate_left
  · rw [size_eq S hg,size_eq S hf]
    exact mul_le_mul (graph_bounds _).2.2.2 (graph_bounds _).2.2.2 (norm_nonneg _) (norm_nonneg _)
  intro z x
  simp only [waveJet,gen,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,along,id_eq,
    times,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have hb := mul_le_mul_of_nonneg_right (S.shift.lower z)
    (mul_nonneg (norm_nonneg (g z x)) (norm_nonneg (f z x)))
  rw [← sq_abs (S.A z)] at hb
  linarith only [hb]

lemma generated (S : Scale) (d : Letter) (hg : rapidWave g) (hf : rapidWave f) :
    period * ‖bracket g (gen d f)‖ ≤ size S g * size S f := by
  cases d with
  | vertical => exact horizontal S hg hf 0 1
  | angle => exact horizontal S hg hf 0 2
  | phase => exact coordinate S hg hf

lemma mass_step (S : Scale) (d : Letter) (hf : rapidWave f) :
    period * waveNorm (gen d f)^2 ≤ size S (gen d f) * size S f := by
  rw [sq,← Trial.self_norm (gen_rapid d hf)]
  exact generated S d (gen_rapid d hf) hf

lemma wave_bound (S : Scale) (hf : rapidWave f) :
    waveNorm f ≤ size S f / Real.sqrt period := by
  have hr : Rep _ f := (lifted S hf).val
  rw [hr.normalized,size_eq S hf]
  exact div_le_div_of_nonneg_right (graph_bounds _).1 (Real.sqrt_nonneg _)


end Corner.GraphBounds
