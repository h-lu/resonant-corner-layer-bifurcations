module
public import Resonant.GroundForm.Test

@[expose] public noncomputable section
namespace Corner.GroundForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T U : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
variable {F G : Strip.Field} {d₁ d₂ : ℝ → ℂ} {U V : Line} {p₀ : Plane} {y₁ y₂ : Meridian.H}

abbrev Array3 := Axis → Axis → Strip.Field

def assemble (S : Scale) (Q : Array3) : Op S :=
  ∑ i, ∑ j, entry S (Q i j) i j

structure Estimates (h C : ℝ) (k : ℕ) (Q : Array3) : Prop where
  pos : 0 < C
  slab : ∀ i j, Slab h (Q i j)
  symm : ∀ i j, Q i j = Q j i
  first : ∀ i j, Sized (Q i j) k (scale h (C*h) i j)
  second : ∀ i j, Tested h C k i j (Q i j)

def bound (C D h : ℝ) (k : ℕ) := 9 * (C * (h * Trial.width h ^ k)) * D^2

def total (S : Scale) (C D : ℝ) (k : ℕ) := 9 * C * gain S k * D^2

lemma total_pos (S : Scale) (hc : 0 < C) (hd : 0 < D) (k : ℕ) :
    0 < total S C D k := by have := gain_pos S k; unfold total; positivity

lemma tiny (C D : ℝ) (k : ℕ) : Tendsto (fun h => bound C D h k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [bound,mul_zero,zero_mul] using
    (((Trial.widths k).const_mul C).const_mul 9).mul_const (D^2)

lemma sum_real {A : Axis → Axis → ℝ} (hp : ∀ i j, |A i j| ≤ c) :
    |∑ i, ∑ j, A i j| ≤ 9*c := by
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun i _ => (norm_sum_le ..).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      (Real.norm_eq_abs _).trans_le (hp i j))))).trans_eq ?_)
  simp [Axis]
  ring

namespace Estimates
variable {Q : Array3} (H : Estimates h C k Q)
include H

lemma uniform (hh : 0 ≤ h) (i j : Axis) (p : Plane) :
    |Q i j p| ≤ scale h (C * (h * Trial.width h ^ k)) i j := by
  by_cases hp : InBand h p
  · have he : height k p.1 ≤ Trial.width h ^ k :=
      pow_le_pow_left₀ (by positivity) (add_le_add_right hp _) _
    refine (H.first i j p).trans ((mul_le_mul_of_nonneg_left he
      (scale_nn hh (mul_nonneg H.pos.le hh) i j)).trans_eq ?_)
    unfold scale
    ring
  rw [(H.slab i j).off _ hp,abs_zero]
  have hw := zero_le_one.trans (Trial.one_width h)
  exact scale_nn hh (mul_nonneg H.pos.le (mul_nonneg hh (pow_nonneg hw k))) _ _

lemma symmetric (S : Scale) : Symmetric (assemble S Q) := by
  have he (i j : Axis) (u w : graph S.A) :
      ⟪entry S (Q i j) i j u,w⟫_ℂ = ⟪u,entry S (Q j i) j i w⟫_ℂ := by
    rw [transpose (H.slab i j).good,H.symm i j]
  intro u w
  simp only [assemble,sum_apply,sum_inner,inner_sum,he]
  rw [Finset.sum_comm]

lemma operator_bound (hm : ModelSmooth M) (hh : 0 ≤ h)
    (hD : Rungs.constant M ≤ D) (u w : graph S.A) :
    ‖⟪u,assemble S Q w⟫_ℂ‖ ≤ bound C D h k *
      Real.sqrt (Rungs.weight M h u) * Real.sqrt (Rungs.weight M h w) := by
  have hw := zero_le_one.trans (Trial.one_width h)
  have he := mul_nonneg H.pos.le (mul_nonneg hh (pow_nonneg hw k))
  simp only [assemble,sum_apply,inner_sum]
  exact (FlatForm.sum_axes (fun i j => general hm hh he hD
    (H.slab i j).good (H.uniform hh i j) u w)).trans_eq (by unfold bound; ring)

end Estimates

end Corner.GroundForm
