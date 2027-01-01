module
public import Resonant.Scalar.Chord
public import Resonant.Scalar.Fading
public import Resonant.Scalar.Extension

@[expose] public noncomputable section
namespace Corner.ScalarModel
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
open Corner.Germ Quadratic
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]


open Away Isolate RankOne
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type} {S : Regime ι} {d k : ι → ℝ} {z : ι → Arg A}

lemma relative_product {u v : ι → ℝ} (hu : Cost S true (fun i => u i - 1))
    (hv : Cost S true (fun i => v i - 1)) :
    Cost S true (fun i => u i * v i - 1) := by
  have hp : Cost S false v := (hv.bounded.add (Cost.const S (1:ℝ))).congr
    (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm)
  exact ((hu.mul hp).add hv).congr (Eventually.of_forall fun _ => by dsimp only; ring)

lemma cost_loss (C : ℝ) (hd : Cost S true d) (hk : Cost S true (fun i => k i - 1))
    (hz : Cost S true z) : Cost S true (fun i => loss C (d i) (k i) (z i)) := by
  have h₁ := flat_map secant_reg hz
  rw [secant_one] at h₁
  have h₂ := relative_product hk h₁
  have h₃ : Cost S true (fun i => |k i * secant (z i) - 1|) :=
    Cost.of_le h₂ (Eventually.of_forall fun _ => (Real.norm_of_nonneg (abs_nonneg _)).le)
  have hp : Cost S false k := (hk.bounded.add (Cost.const S (1:ℝ))).congr
    (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm)
  exact h₃.add (((show Cost S true (fun i => d i^2) by
    simpa only [sq] using hd.mul hd.bounded).mul_left hp).mul (Cost.const S C))

structure Accurate (L : A →L[ℝ] F) (d k e : ℝ) (z : Arg A) : Prop where
  spectral : |ratio z - 2| ≤ e
  distance : ∀ b : ℝ, 0 ≤ b → d^5*(2*z.2) = b*k → 0 ≤ z.2 →
    ∀ v : A, ‖L v‖ = 1 →
      |‖L (state d v z - state d v (Corner.Germ.flip z))‖ - b| ≤ (e/2)*b

lemma accurate (L : A →L[ℝ] F) (hp : ∀ᶠ i in S.l, 0 < d i) (hd : Cost S true d)
    (hk : Cost S true (fun i => k i - 1)) (hz : Cost S true z) (j : ℝ) :
    ∀ᶠ i in S.l, Accurate L (d i) (k i) (S.h i^j) (z i) := by
  obtain ⟨C,_,hC⟩ := rem_bound L
  have h₁ := flat_map ratio_reg hz
  rw [ratio_two] at h₁
  have h₂ := cost_loss C hd hk hz
  filter_upwards [hp,h₁ j,(flat_zero hz).eventually secant_eq,(flat_zero hz).eventually hC,
    Isolate.small h₂ j (show (0:ℝ) < 1/2 by norm_num)] with i h h₁ he hr hl
  refine ⟨h₁,fun b hb hs ht v hv => (state_estimate L h ht hb hs hv he hr).trans ?_⟩
  rw [mul_comm b,div_eq_inv_mul]
  rw [one_div] at hl
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hl.le) hb


lemma root_accuracy (L : A →L[ℝ] F) {p : ι → Param A}
    (h : Cost S true p) (hp : ∀ᶠ i in S.l, 0 < d i) (hd : Cost S true d)
    (hk : Cost S true (fun i => k i - 1)) (j : ℝ) :
    ∀ᶠ i in S.l, |scale (p i) - 1| ≤ S.h i^j ∧
      ∀ q : ℝ, q^2 = -(form A).value (p i) → Accurate L (d i) (k i) (S.h i^j) (p i,q) := by
  have hs := flat_map scale_reg h
  rw [scale_one] at hs
  let B := fun i => {q : ℝ | q^2 = -(form A).value (p i)}
  have ht := range_fst S B
  have hv := flat_image ((form A).reg f_reg) ((form A).zero f_axis) h
  have hq : Cost (across S B) true Prod.snd :=
    flat_square (pull hv ht (fun _ => rfl)) (over_iff.mpr (Eventually.of_forall fun _ _ h => h))
  have h₁ := accurate L (S := across S B) (ht.eventually hp) (pull hd ht (fun _ => rfl))
    (k := fun i => k i.1) (pull hk ht (fun _ => rfl))
    ((pull (S := across S B) h ht (fun _ => rfl)).prod hq) j
  exact (hs j).and (over_iff.mp h₁)

end Corner.ScalarModel
