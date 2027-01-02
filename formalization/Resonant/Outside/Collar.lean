module
public import Resonant.Outside.Trace

/-! Work in the larger tube supplied by the frozen geometry. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {c C : ℝ} {U : Field N}
variable {x y : E N} {K R : ℝ}
variable {D B θ r : ℝ} {M : ℕ}
variable {f : Field N} {e a : E N} {k : ℕ}

structure Collar (d : Data N) where
  R : ℝ
  radius : d.r₀ < R
  ρ : Field N
  π : E N → E N
  local_info : ∀ x, infDist x d.surface < R → x ∈ d.Ω ∧
    ContDiffAt ℝ ∞ ρ x ∧ ContDiffAt ℝ ∞ π x ∧ π x ∈ d.surface ∧
    x = d.atR (π x) (ρ x) ∧ |ρ x| = infDist x d.surface ∧
    (∀ z ∈ d.surface, dist x z = |ρ x| → z = π x) ∧ (0 < ρ x ↔ 0 < d.q x)
  inverse : ∀ y ∈ d.surface, ∀ t : ℝ, |t| < R → ρ (d.atR y t) = t ∧ π (d.atR y t) = y

lemma collar (hd : Geometry d) : Nonempty (Collar d) := by
  obtain ⟨_,R,hR,ρ,π,h,h'⟩ := hd.tube
  exact ⟨R,hR,ρ,π,h,h'⟩

lemma normal_reg (hd : Geometry d) (hy : y ∈ d.surface) : ContDiffAt ℝ 1 d.normal y := by
  have hg : ContDiffAt ℝ 1 (gradient d.q) y :=
    smooth_grad ((hd.gap_smooth _ hy.1).of_le (by simp))
  have hp : 0 < ‖gradient d.q y‖ := hd.positive _ hy
  exact ((hg.norm ℝ (norm_pos_iff.mp hp)).inv hp.ne').smul hg

lemma normal_norm (hd : Geometry d) (hy : y ∈ d.surface) : ‖d.normal y‖ = 1 := by
  have hp : 0 < ‖gradient d.q y‖ := hd.positive _ hy
  rw [Data.normal,Data.κ,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    inv_mul_cancel₀ hp.ne']

lemma tube_distance (hd : Geometry d) (hy : y ∈ d.surface) (t : ℝ) :
    dist (d.atR y t) y = |t| := by
  rw [dist_eq_norm,Data.atR,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,normal_norm hd hy,mul_one]

namespace Collar
variable (T : Collar d)

lemma pos (hd : Geometry d) : 0 < T.R := hd.tube.1.trans T.radius

lemma near (hd : Geometry d) (hy : y ∈ d.surface) : ∀ᶠ x in 𝓝 y, infDist x d.surface < T.R := by
  filter_upwards [ball_mem_nhds y (T.pos hd)] with x hx
  exact (infDist_le_dist_of_mem hy).trans_lt (mem_ball.mp hx)

lemma base (hd : Geometry d) (hy : y ∈ d.surface) : T.ρ y = 0 ∧ T.π y = y := by
  have hr := T.inverse y hy 0 (by rw [abs_zero]; exact T.pos hd)
  simpa [Data.atR] using hr

include T
lemma interior (hd : Geometry d) (hy : y ∈ d.surface) (hr : |r| < d.r₀) :
    d.atR y r ∈ d.Ω := by
  refine (T.local_info _ ((infDist_le_dist_of_mem hy).trans_lt ?_)).1
  rw [tube_distance hd hy]
  exact hr.trans T.radius

lemma away (hd : Geometry d) (hy : y ∈ d.surface) (hr : |r| < d.r₀) (hr' : r ≠ 0) :
    d.q (d.atR y r) ≠ 0 := by
  intro h
  have hs : d.atR y r ∈ d.surface := ⟨subset_closure (T.interior hd hy hr),h⟩
  exact hr' ((T.inverse _ hy _ (hr.trans T.radius)).1.symm.trans (T.base hd hs).1)

lemma trace_diff (hd : Geometry d) (hy : y ∈ d.surface) (hr : |r| < d.r₀)
    (hu : ClassicalField d u) : DifferentiableAt ℝ (traceError d u r) y := by
  have hx := subset_closure (T.interior hd hy hr)
  have hf : DifferentiableAt ℝ (fun w => d.atR w r) y :=
    differentiableAt_id.add (((normal_reg hd hy).differentiableAt (by decide)).const_smul r)
  have h₁ := ((hu.1 _ hx).differentiableAt (by decide)).comp y hf
  have h₂ := ((hd.mean_smooth _ hx).differentiableAt (by simp)).comp y hf
  apply (h₁.sub h₂).sub
  by_cases hr' : r = 0
  · simp only [hr',ite_true]; exact differentiableAt_const _
  · simp only [hr',ite_false]
    exact (((hd.gap_smooth _ hx).differentiableAt (by simp)).comp y hf).abs (T.away hd hy hr hr')

end Collar
end Corner.Outside
