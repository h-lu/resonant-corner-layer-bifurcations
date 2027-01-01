module
public import Resonant.MeanSpec.Source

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
variable (H : Trial R v B S D Λ a δ P F)
include H

lemma Trial.displacement : ∃ C > 0, ∀ᶠ i in R.l, ‖sample B (field B P F i) - mean B‖ ≤ C := by
  obtain ⟨_,_,C,hC,hb⟩ := H.lower
  refine ⟨C*(1+‖gap B‖),by positivity,?_⟩
  filter_upwards [hb,H.read,R.scale] with i hh hu hp
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  rw [Real.norm_eq_abs,ContinuousMap.sub_apply,← hu x,mean_apply]
  have hi := hh.2 x x.2
  rw [potF,Z,abs_div,abs_mul,abs_of_pos two_pos,abs_of_pos hp.1,div_le_iff₀ hp.1,weight,
    mul_assoc,add_mul,one_mul,div_mul_cancel₀ _ hp.1.ne'] at hi
  have hx : |B.d.q x| ≤ ‖gap B‖ := (Real.norm_eq_abs _).symm.le.trans ((gap B).norm_coe_le_norm x)
  exact (le_mul_of_one_le_left (abs_nonneg _) one_le_two).trans
    (hi.trans (mul_le_mul_of_nonneg_left (add_le_add hp.2 hx) hC.le))

lemma Trial.jets (n : ℕ) :
    Away.Jets R false n (fun i => sample B (field B P F i)) := by
  induction n with
  | zero =>
    obtain ⟨C,hC,hb⟩ := H.displacement
    refine Cost.of_le (Rate.const R (show 0 ≤ C + ‖mean B‖ by positivity)) ?_
    filter_upwards [hb] with i hi
    simpa using (norm_add_le (sample B (field B P F i)-mean B) (mean B)).trans (add_le_add hi le_rfl)
  | succ n ih =>
    have hq : Away.Jets R false n (fun _ => gap B) := Away.Jets.smooth R n B.ok.gap_smooth
    have ha := ih.sub (Away.Jets.smooth (B := B) R n B.ok.mean_smooth)
    have hf : Away.Jets R false n (fun i => rhs (R.h i ^ 3) (sample B (field B P F i)) 0 +
        R.h i ^ 2 • forcing R B D Λ P F i) := by
      simp only [rhs,add_zero,sq]
      exact (((ih.smul (Cost.pow R 3)).add (hq.mul hq)).sub (ha.mul ha)).add
        ((H.force_jets n).smul ((Cost.h R).mul (Cost.h R)))
    refine hf.resolve ?_
    filter_upwards [R.pos,H.regular,H.read,H.force_read] with i hi hi' hui hpi
    exact reference_eq (U := adjustedField B P F i) hi hi'.1 hui hpi


end Corner.MeanSpec
