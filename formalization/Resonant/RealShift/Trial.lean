module
public import Resonant.RealShift.Imaginary

@[expose] public noncomputable section
namespace Corner.RealShift
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open Harmonics Ripple Pencil TransportFlow
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {Z : Peel.Entries} {A : RaySeries.Terms} {e : RaySeries.Shifts} {P : RaySeries.Powers}
  {B D : ℝ → Wave} {Q : Action} {i j n m l : ℕ} {h k C b t a z x : ℝ}
  {f g u w : Wave} {q : Window v M} {X Y : Window v M → Wave}
  {d r : Window v M → ℂ} {I J : Axis} {α β : ℂ}
open Truncated
variable {T : ℕ → Strip.Field} {W : ℝ → Strip.Field} {R : Axis → Action}
open Flux FluxSeries
variable {G : Axis → Wave} {ε K : ℝ} {y : Meridian.graph S.A} {Y₀ : Axis → H}


lemma major_add {c : ℝ} (hf : Major f b) (hg : Major g c) : Major (f+g) (b+c) := by
  intro z x
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (sq_nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add (hf _ _) (hg _ _)

lemma major_scale (hf : Major f b) (ha : ‖α‖ ≤ a) : Major (α • f) (a*b) := by
  intro z x
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul]
  rw [mul_left_comm]
  exact mul_le_mul ha (hf _ _) (by positivity) ((norm_nonneg _).trans ha)

def factor (K : ℝ) := 1 + allowance K * K

lemma factor_pos (hK : 0 ≤ K) : 0 < factor K :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (nonneg hK) hK)

theorem real_trial (hv : Calibrated v) (hs : S.L.potential = v.lower) (hd : Valid M h)
    (H : ComplexTrial v M S h a ε α u G) (hu : Sized u h K)
    (hn : 1/2 ≤ waveNorm u ^ 2) :
    Flux.Trial v M S h 1 (a+α.re) (factor K * ε) u G := by
  refine ⟨H.rapid,H.rows,?_,fun i => major_of_le (H.row i) ?_⟩
  · rw [real_total]
    have he : ‖(α.im:ℂ)*Complex.I‖ ≤ allowance K * ε := by
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact imaginary hv hs hd H hu hn
    exact major_of_le (major_add H.bulk (major_scale hu.wave he)) (by unfold factor; exact le_of_eq (by ring))
  exact le_mul_of_one_le_left H.bulk.pos
    (le_add_of_nonneg_right (mul_nonneg (nonneg hu.wave.pos) hu.wave.pos))

lemma enlarge (H : Flux.Trial v M S h 1 a b u G) (he : b ≤ C) :
    Flux.Trial v M S h 1 a C u G :=
  ⟨H.wave,H.rows,major_of_le H.bulk he,fun i => major_of_le (H.row i) he⟩


end Corner.RealShift
