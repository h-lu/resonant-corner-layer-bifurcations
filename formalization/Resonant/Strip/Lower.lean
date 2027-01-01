module
public import Resonant.Strip.Minimum

@[expose] public noncomputable section
namespace Corner.Strip
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale}
variable {F G : Field}
variable {u₀ u₁ : Triple} {i₀ j₀ : Axis} {r : Row} {P Q : Matrix}


lemma size_nonneg (S : Scale) (p : Plane) (u : Triple) : 0 ≤ size S p u := by
  unfold size
  positivity

lemma diagonal_blend (S : Scale) (M : Cylinder) (h : ℝ) (p : Plane) (u : Triple) :
    (blended S M h p u u).re =
      (1-switch M h p.1)*(polar (flat S M h p) u u).re +
      switch M h p.1*(polar (curved M h p) u u).re := by
  rw [blend_eq]
  simp [Complex.mul_re]

lemma convex_lower {x y z s b : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hx : z ≤ x+b)
    (hy : s ≠ 0 → z ≤ y+b) : z ≤ (1-s)*x+s*y+b := by
  by_cases h : s = 0
  · simpa [h] using hx
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hs'),
    mul_le_mul_of_nonneg_left (hy h) hs]

structure Bound (S : Scale) (M : Cylinder) (h : ℝ) where
  valid : Valid M h
  shift : ℝ
  coef : ℝ
  pos : 0 < coef
  large : 0 < shift
  lower : ∀ p : Plane, p.2 ∈ Ico 0 period → ∀ u,
    coef * size S p u ≤ (blended S M h p u u).re + shift*‖u 0‖^2

def Valid.bound (d : Valid M h) (S : Scale) : Bound S M h := by
  let a := (d.shift_exists S).choose
  have ha := (d.shift_exists S).choose_spec
  let c := (d.local_bound S ha.2.2).choose
  have hc := (d.local_bound S ha.2.2).choose_spec
  have h₀ := d.hp
  have h₁ := d.rho
  refine ⟨d,a,min c (min 1 ((h*M.ρ)^2)),
    lt_min hc.1 (lt_min one_pos (sq_pos_of_pos (mul_pos h₀ h₁))),ha.1,fun p hp u => ?_⟩
  rw [diagonal_blend]
  refine convex_lower (d.sw _).1 (d.sw _).2
    (flat_bound S M h ha.2.1 ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) p u) (fun hn => ?_)
  have hin : InBand h p := le_of_not_gt fun ht => hn (d.off ht.le)
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (size_nonneg _ _ _)).trans
    (hc.2 p (band_mem hin hp) u)


end Corner.Strip
