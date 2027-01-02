module
public import Resonant.Scalar.Interior
public import Resonant.Germ.Disks

@[expose] public noncomputable section
namespace Corner.ScalarModel
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
open Corner.Germ Quadratic
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]


open Away Isolate RankOne
variable {ι : Type} {S : Regime ι} {p : ι → Param A} {a s : ι → ℝ}
  (h : Morse.Rates S (form A) p a s)
include h

lemma mu_flat : Cost (narrow S) true (fun i => mu (p i.1) (s i.1) i.2) := by
  have hc := poly (ratio_reg.continuousAt.tendsto.comp h.narrow_zero)
  refine ((narrow_var S).mul hc).congr ?_
  filter_upwards [h.narrow_zero.eventually realAt,(shrink_fst S).eventually h.s_pos] with i hi hp
  simp only [Function.comp_apply,mu,hi.split,← mul_assoc,mul_div_cancel₀ _ hp.ne']

lemma lines (T L : ℝ) : ∀ᶠ b : ℝ in atTop, ∀ᶠ i in S.l, ∀ y : ℝ, |y| ≤ S.h i ^ b →
    LineAt (p i) (a i) (s i) (S.h i^T) (S.h i^L) y ∧
      (∀ᶠ x in 𝓝 (p i,y/s i), RealAt x) ∧ ContDiffAt ℝ ω level (p i,y/s i) := by
  change ∀ᶠ i in (narrow S).l,
    LineAt (p i.1) (a i.1) (s i.1) (S.h i.1^T) (S.h i.1^L) i.2 ∧
      (∀ᶠ x in 𝓝 (p i.1,i.2/s i.1), RealAt x) ∧ ContDiffAt ℝ ω level (p i.1,i.2/s i.1)
  filter_upwards [h.narrow_zero.eventually realAt.eventually_nhds,
    h.narrow_zero.eventually (level_reg.eventually (by simp)),
    Isolate.small h.back_narrow T one_pos,Isolate.small (mu_flat h) L
      (show (0:ℝ) < 1/3 by norm_num)] with i hr hg hi hm
  rw [one_mul,Real.norm_eq_abs] at hi
  rw [Real.norm_eq_abs,one_div,inv_mul_eq_div] at hm
  exact ⟨⟨hr.self_of_nhds,hi,hm⟩,hr,hg⟩

lemma domains (T L : ℝ) : ∀ᶠ b : ℝ in atTop, ∀ᶠ i in S.l,
    Interior (p i) (a i) (s i) (S.h i^T) (S.h i^L) (S.h i^b) := by
  filter_upwards [h.fits (series A).pos,lines h T L,
    h.disks complexAt.eventually_nhds] with b hb hl hd
  filter_upwards [h.origin.eventually center.eventually_nhds,S.pos,h.a_pos,h.s_pos,hb,
    h.small_min b,hl,hd] with i hc hp ha hs hi hm hl hd
  exact interior ⟨ha,hs,Real.rpow_pos_of_pos hp b,hi,hc.self_of_nhds,hm⟩ hc hl hd

end Corner.ScalarModel
