module
public import Resonant.RealShift.Parts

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


lemma eval_bound (hy : ∀ i, ‖Doublet.jet S h i y‖ ≤ K) (hY : ∀ i, ‖Y₀ i‖ ≤ b) :
    ‖Flux.evaluate h y Y₀‖ ≤ 3*(K*b) := by
  unfold Flux.evaluate
  refine (norm_sum_le ..).trans ?_
  have he (i : Axis) : ‖(FlatForm.wt h i:ℂ) * ⟪slot S i y,Y₀ i⟫_ℂ‖ ≤ K*b := by
    have hh := (norm_inner_le_norm (𝕜 := ℂ) (Doublet.jet S h i y) (Y₀ i)).trans
      (mul_le_mul (hy i) (hY i) (norm_nonneg _) ((norm_nonneg _).trans (hy i)))
    rwa [Doublet.jet,smul_apply,inner_smul_left,Complex.conj_ofReal] at hh
  exact (Finset.sum_le_sum (fun i _ => he i)).trans_eq (by simp)

lemma pair (hv : Calibrated v) (hs : S.L.potential = v.lower) (hd : Valid M h)
    (H : ComplexTrial v M S h a ε α u G) (hu : Sized u h K) :
    ‖⟪Meridian.lift S H.rapid,Corner.Duo.defect (Rungs.family S M h 1 0) a
        (Meridian.lift S H.rapid)⟫_ℂ - α * (‖rep u‖^2:ℝ)‖ ≤
      4 * (K*baseSize) * (ε*baseSize) := by
  have hf := Meridian.read (Meridian.mem H.rapid)
  have he := ((flat_rep hv H.rapid M h a).add
    ((div_rep H.rows h).smul (((1:ℝ):ℂ)*h)))
  have ht : WaveL2 (Flux.total v M h 1 a u G) := he.mem
  have h₁ := H.bulk.bound ((Meridian.read ht).sub (hf.smul α))
  have h₂ := (norm_inner_le_norm (𝕜 := ℂ) (rep u) _).trans
    (mul_le_mul (hu.wave.bound hf) h₁ (norm_nonneg _) (mul_nonneg hu.wave.pos base_pos.le))
  have h₃ := eval_bound (fun i => (hu.parts i).bound (Doublet.jet_rep S h i H.rapid))
    (fun i => (H.row i).bound (remainder_rep hd H.rapid H.rows i))
  rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K] at h₂
  rw [Flux.split hv hs hd H.rapid H.rows,J_lift,Complex.ofReal_one,one_mul,Complex.ofReal_pow,add_sub_right_comm]
  exact (norm_add_le ..).trans ((add_le_add h₂ h₃).trans_eq (by ring))


end Corner.RealShift
