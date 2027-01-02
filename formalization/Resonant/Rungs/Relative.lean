module
public import Resonant.Rungs.Size

@[expose] public noncomputable section
namespace Corner.Rungs
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}


def Relative (S : Scale) (M : Cylinder) (h δ : ℝ) :=
  0 ≤ δ ∧ ∀ u w : graph S.A, ‖⟪u,patch S M h w⟫_ℂ‖ ≤
    δ * Real.sqrt (weight M h u) * Real.sqrt (weight M h w)

lemma relative (hm : ModelSmooth M) (hd : Valid M h)
    (hc : FlatForm.Control S M h c) : Relative S M h (9 * c * constant M ^ 2) := by
  have hp := hc.1
  have hK := constant_pos hm
  refine ⟨by positivity,fun u w => ?_⟩
  simp only [patch,sum_apply,inner_sum]
  have h₀ (i j : Axis) : ‖⟪u,entry S (Strip.correction S M h i j) i j w⟫_ℂ‖ ≤
      c * (constant M * Real.sqrt (weight M h u)) * (constant M * Real.sqrt (weight M h w)) := by
    rw [entry_pair]
    refine ((norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left
      (FlatForm.mult_bound (hd.corrected S i j).good (hc.2 i j) _) (norm_nonneg _))).trans ?_
    have he := mul_le_mul (slot_size hm h u i) (slot_size hm h w j)
      (mul_nonneg (FlatForm.wt_nonneg hd.hp.le j) (norm_nonneg _)) (by positivity)
    calc
      _ = c * (FlatForm.wt h i * ‖slot S i u‖ * (FlatForm.wt h j * ‖slot S j w‖)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left he hp).trans_eq (by ring)
  exact (FlatForm.sum_axes h₀).trans_eq (by ring)

lemma small (hm : ModelSmooth M) (hf : FlatForm.Small S M) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Relative S M h (C * Trial.rate h) := by
  obtain ⟨C,hC,hb⟩ := hf
  have hp := constant_pos hm
  refine ⟨9*C*constant M^2,by positivity,?_⟩
  filter_upwards [hb,valid hm] with h hc hd
  rw [show 9*C*constant M^2*Trial.rate h = 9*(C*Trial.rate h)*constant M^2 by ring]
  exact relative hm hd hc

lemma Relative.diag (hr : Relative S M h δ) (u : graph S.A) :
    |energy (patch S M h) u| ≤ δ * weight M h u := by
  have he := hr.2 u u
  rw [mul_assoc,Real.mul_self_sqrt (weight_nn ..)] at he
  exact (Complex.abs_re_le_norm _).trans he


end Corner.Rungs
