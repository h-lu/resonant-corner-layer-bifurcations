module
public import Resonant.MeanSpec.Number

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}
structure Wave (R : Regime ι) (v : Normal) (B : Base N) (S : Set (Field N)) (D : Set (E N))
    (Λ : Refs N) (a : ℝ) (δ : Line) (P F : ι → Field N) (α : ι → ℝ)
    (Y : ι → Field N) : Prop where
  site : Trial R v B S D Λ a δ P F
  event : ∀ᶠ i in R.l, α i ≤ a ∧ Mode B.d (R.h i) (field B P F i) (α i) (Y i)

namespace Wave
variable (M : Wave R v B S D Λ a δ P F α Y)
include M

lemma read : ∀ᶠ i in R.l, Realizes B (Y i) (sample B (Y i)) :=
  M.event.mono fun _ hi => read_sample B (classical_cont hi.2.1)

lemma smooth : ∀ᶠ i in R.l, ∃ g, Smooth B.d.closed g ∧ Same B.d (Y i) g := by
  filter_upwards [M.site.regular,R.pos,M.event] with i hi hp he
  exact mode_rep B hp hi.1 hi.2 he.2

lemma value : Cost R false α := by
  obtain ⟨C,hC,h⟩ := M.site.floor
  refine Cost.of_le (Rate.const R (le_max_of_le_left hC.le : 0 ≤ max C a)) ?_
  filter_upwards [h,M.event] with i hi he
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨(neg_le_neg (le_max_left ..)).trans (hi _ ⟨_,he.2⟩),he.1.trans (le_max_right ..)⟩

lemma acts : ∀ᶠ i in R.l, Acts (R.h i) (sample B (field B P F i)) (sample B (Y i)) (α i • sample B (Y i)) := by
  filter_upwards [M.site.regular,R.pos,M.event] with i hi hp he
  exact sample_acts B hp hi.1 he.2

lemma cost : Cost R false (fun i => sample B (Y i)) := by
  have hp : Cost R false (fun i => pot (R.h i ^ 3) (sample B (field B P F i))) := by
    have hh := (Cost.const R (2:ℝ)).mul (Cost.power R (-(3:ℕ):ℝ))
    refine (((M.site.jets 0).value.sub (Cost.const R (mean B))).smul hh).congr ?_
    filter_upwards [R.pos] with i hi
    rw [pot,div_eq_mul_inv,Real.rpow_neg hi.le,Real.rpow_natCast]
  have ha : Cost R false (fun i => α i / (R.h i)^2) := by
    refine (M.value.mul (Cost.power R (-(2:ℕ):ℝ))).congr ?_
    filter_upwards [R.pos] with i hi
    rw [div_eq_mul_inv,Real.rpow_neg hi.le,Real.rpow_natCast]
  apply Isolate.fixed_cost hp ha
  filter_upwards [M.site.regular,R.pos,M.event] with i hi hh he
  exact ⟨sample_fixed B hh hi.1 he.2,sample_unit B he.2⟩

lemma jets (n : ℕ) : Away.Jets R false n (fun i => sample B (Y i)) := by
  induction n with
  | zero => exact M.cost
  | succ n ih =>
    refine (((potential_jets (M.site.jets n)).mul ih).add
      ((ih.smul M.value).smul (Cost.h R))).resolve ?_
    exact M.acts.mono fun _ hi => Acts.iff_eq.mp hi

end Wave



end Corner.MeanSpec
