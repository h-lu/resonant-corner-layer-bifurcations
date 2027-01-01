module
public import Resonant.PairDerivative.Size

@[expose] public noncomputable section
namespace Corner.PairDerivative
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open Away Isolate
variable {ι κ : Type} {R : Regime ι} {S : Regime κ} {f g q : ι → ℝ}
  {v₀ : ι → E k} {b₀ : Bool} {i₀ : κ → ι}
open SlowScale PairRegime
variable {u : ι → Item} {z : Item}
variable {ξ η : E 4} {X Y : ι → E 4} {v : Item}

lemma nonneg (z : Item) : 0 ≤ weight z := by unfold weight; positivity

lemma regular (z : Item) : ContDiff ℝ ∞ z.field := PairCubic.regular _ _ _

lemma second (z : Item) (x : E 4) : ‖iteratedFDeriv ℝ 2 z.field x‖ ≤ weight z * ‖x‖ := by
  have he := SpatialJet.gain (n := 2) (a := weight z)
    (fun _ _ => (regular z).contDiffAt) (fun _ _ => third z _) (le_refl ‖x‖)
  rwa [second_zero,norm_zero,zero_add] at he

lemma field_bound (z : Item) (hx : ‖ξ‖ ≤ r) (hy : ‖η‖ ≤ r) :
    ‖fderiv ℝ z.field ξ - fderiv ℝ z.field η‖ ≤ weight z*r*‖ξ-η‖ := by
  apply (convex_closedBall (0:E 4) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x _ => (((regular z).contDiffAt (x := x)).fderiv_right
      (m := ∞) (by simp)).differentiableAt (by simp)) _ (by simpa) (by simpa)
  intro x hu
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
  exact (second z x).trans (mul_le_mul_of_nonneg_left (by simpa using hu) (nonneg z))

lemma estimate (z : Item) (hx : ‖ξ‖ ≤ r) (hy : ‖η‖ ≤ r) :
    ‖fderiv ℝ z.model ξ - fderiv ℝ z.model η‖ ≤ weight z*r*‖ξ-η‖ := by
  rw [Item.model,DilateField.fderiv_base _ (regular z),DilateField.fderiv_base _ (regular z),
    add_sub_add_left_eq_sub]
  exact field_bound z hx hy

lemma origin (z : Item) (hx : ‖ξ‖ ≤ r) :
    ‖fderiv ℝ z.field ξ‖ ≤ weight z*r*r := by
  have h := field_bound z hx (η := 0) (by rw [norm_zero]; exact (norm_nonneg _).trans hx)
  unfold Item.field at h
  rw [PairSlice.zero_deriv,sub_zero,sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left hx
    (mul_nonneg (nonneg _) ((norm_nonneg _).trans hx)))

lemma slow (h : PairRegime.Family R u) : Slow R (fun i => weight (u i)) :=
  (Slow.const _ _).mul ((Slow.const _ _).mul (h.B.abs.add h.C.abs))

end Corner.PairDerivative
