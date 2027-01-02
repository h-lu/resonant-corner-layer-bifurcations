module
public import Resonant.Rungs.Coarse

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


lemma weight_controls (M : Cylinder) (h : ℝ) (u : graph S.A) :
    min 1 ((h*M.ρ)^2) * ‖u‖^2 ≤ weight M h u := by
  rw [graph_norm,weight_eq,mul_add,mul_add,mul_add]
  have ha (x : ℝ) := mul_le_of_le_one_left (sq_nonneg x) (min_le_left (1:ℝ) ((h*M.ρ)^2))
  exact add_le_add (add_le_add (add_le_add (ha _) (ha _))
    (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _))) (ha _)

structure Arc (S : Scale) (M : Cylinder) (h δ : ℝ) : Prop where
  valid : Valid M h
  rel : Relative S M h δ
  small : δ ≤ 1/2

namespace Arc
variable (F : Arc S M h δ)
include F

lemma controls (ht : t ∈ Icc (0:ℝ) 1) (u : graph S.A) (m : ℕ) :
    weight M h u / 2 ≤ energy (family S M h t m) u + S.d * Rayleigh.mass u := by
  have he := (abs_le.mp (F.rel.along ht u)).1
  have hx := mul_le_mul_of_nonneg_right F.small (weight_nn M h u)
  have hy : 0 ≤ (h*m)^2 * Rayleigh.mass u := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [Rungs.along]
  unfold weight at *
  linarith only [he,hx,hy]

def problem (ht : t ∈ Icc (0:ℝ) 1) (m : ℕ) : Problem S where
  T := family S M h t m
  symm := symm_plus ((symmetric_central S M h).add ((F.valid.symm_patch S).scale t)) _
  shift := S.d
  coef := min 1 ((h*M.ρ)^2) / 2
  pos := div_pos (lt_min zero_lt_one (sq_pos_of_pos (mul_pos F.valid.hp F.valid.rho))) (by norm_num)
  bound u := by
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (weight_controls M h u) (by norm_num)).trans (F.controls ht u m)

end Arc


end Corner.Rungs
