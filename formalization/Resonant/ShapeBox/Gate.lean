module
public import Resonant.ShapeBox.Potential

@[expose] public noncomputable section
namespace Corner.ShapeBox
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull Strip
open ShapeStrip ShapeCut ShapeKinetic ShapeSlide
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι : Type} {R : Regime ι} {p : ι → Plane} {d : ι → ℝ}
  {S : Scale} {i j : Axis} {m n k : ℕ} {ρ h t z x C : ℝ} {q : Plane}
  {v : Normal} {P : Revolution} {B : Block v P} {U : ShapeODE.Profile}
  {F : ι → ShapeCut.Box → ℝ}

def ratio (p : Plane) := (p.1 / (1 + p.2*p.1))^2

lemma ratio_eq (hh : 0 < h) (he : Real.log h ≠ 0) (t : ℝ) :
    (Rlog (h * Real.exp t))⁻¹ = ratio ((Real.log h)⁻¹,t) := by
  rw [ratio,Rlog,one_div,Real.log_inv,neg_sq,Real.log_mul hh.ne' (Real.exp_pos _).ne',
    Real.log_exp,← inv_pow]
  congr 1
  rw [div_eq_mul_inv,← mul_inv,show Real.log h * (1+t*(Real.log h)⁻¹) =
    Real.log h + t by rw [mul_add,mul_one,mul_left_comm,mul_inv_cancel₀ he,mul_one]]

lemma logarithm (R : Regime ι) : ∀ᶠ l in R.l, (Real.log (R.h l))⁻¹ ∈ Icc (-1:ℝ) 1 ∧
    Real.log (R.h l) ≠ 0 := by
  filter_upwards [R.down.eventually (Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_le_atBot (-1)))] with l hl
  have hn : Real.log (R.h l) < 0 := hl.trans_lt (by norm_num)
  have he : 1 ≤ |Real.log (R.h l)| := by rw [abs_of_neg hn]; linarith
  exact ⟨abs_le.mp (by rw [abs_inv]; exact inv_le_one_of_one_le₀ he),hn.ne⟩

namespace Sample
variable (H : Sample B R d p)
include H

lemma scale_log (n : ℕ) :
    Path R (Spot p) false n (fun l u => (Rlog (time R l u))⁻¹) := by
  have ha : Cost R false (fun l => (Real.log (R.h l))⁻¹) :=
    Cost.of_le (Rate.const R zero_le_one) ((logarithm R).mono fun _ hl => abs_le.mpr hl.1)
  have he := (Run.fixed (n := n) ha).prod (H.instant n)
  have hh : IsCompact (Icc (-1:ℝ) 1 ×ˢ ({0} : Set ℝ)) := isCompact_Icc.prod isCompact_singleton
  have hf : ∀ p ∈ Icc (-1:ℝ) 1 ×ˢ ({0} : Set ℝ), ContDiffAt ℝ ∞ ratio p := by
    rintro ⟨a,b⟩ ⟨_,hb⟩
    change b = 0 at hb
    subst b
    exact (contDiffAt_fst.div (contDiffAt_const.add (contDiffAt_snd.mul contDiffAt_fst))
      (by simp)).pow 2
  apply (chain (a := Spot p) (F := fun i u => ((Real.log (R.h i))⁻¹,u.2.1))
    (JetPull.compact (a := fun i => ((Real.log (R.h i))⁻¹,(Spot p i).2.1)) hh hf
       ((logarithm R).mono fun _ hl => ⟨hl.1,rfl⟩) n) he).congr
  filter_upwards [logarithm R,R.pos] with l hl hp
  exact Eventually.of_forall fun u => ratio_eq hp hl.2 u.2.1

lemma gate (n : ℕ) : Path R (Spot p) false n
    (fun l u => switch (B.Y (shape d l u)) (time R l u) (axial u)) := by
  have ht : Path R (Spot p) false n (fun l u => axial u / Rlog (time R l u)) := by
    simp only [div_eq_mul_inv]
    exact (H.z_path n).mul (H.scale_log n)
  apply chain (G := fun _ => (Curve.gate : Line)) (hf := ht)
  apply compact (isCompact_Icc (a := (-2:ℝ)) (b := 2)) (fun _ _ => Curve.gate.contDiff.contDiffAt)
  filter_upwards [H.band,R.down.eventually Strip.log_pos] with l hl hp
  rw [time,show (Spot p l).2.1 = 0 from rfl,Real.exp_zero,mul_one]
  apply abs_le.mp
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact hl

end Sample

end Corner.ShapeBox
