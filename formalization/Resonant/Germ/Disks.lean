module
public import Resonant.Germ.Window

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open scoped ContDiff
open Away Isolate RankOne
namespace Morse.Rates
variable {ι : Type} {R : Regime ι} {p : ι → E} {a s : ι → ℝ} {f : E × ℝ → ℝ} {m : Morse f}
  (hr : Rates R m p a s)
include hr

lemma narrow_zero : Tendsto (fun i : ι × ℝ => (p i.1,i.2/s i.1)) (narrow R).l (𝓝 0) :=
  (hr.origin.comp (shrink_fst R)).prodMk_nhds
    (flat_zero (cost_div (narrow_var R) (narrowed hr.s_inv)))

lemma back_narrow : Cost (narrow R) true (fun i => m.back (p i.1) (a i.1) (s i.1) i.2) := by
  have h₁ := hr.origin.comp (shrink_fst R)
  have h₂ : Tendsto (fun i => (p i.1,(0:ℝ))) (narrow R).l (𝓝 0) :=
    h₁.prodMk_nhds tendsto_const_nhds
  have hn := cost_div (narrow_var R) (narrowed hr.s_inv)
  have h₃ := flat_comp m.inv.analytic hr.narrow_zero h₂
    (((Cost.zero (Y := E) _ true).prod hn).congr
      (Eventually.of_forall fun i => Prod.ext (sub_self _) (sub_zero _)))
  refine ((h₃.add (narrowed hr.critical)).mul_left (narrowed hr.a_poly)).congr ?_
  filter_upwards [h₁.eventually m.X_center] with i hi
  simp only [Function.comp_apply] at hi
  simp only [back,hi,sub_add_cancel]

lemma disks {P : E × ℂ → Prop} (h : ∀ᶠ z in 𝓝 (0:E × ℂ), P z) :
    ∀ᶠ b : ℝ in atTop, ∀ᶠ i in R.l, ∀ z : ℂ, ‖z‖ ≤ R.h i ^ b → P (p i,z/(s i:ℂ)) := by
  obtain ⟨r,hp,hh⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [decay_of_cost hr.s_inv] with b hb
  filter_upwards [hr.s_pos,(tendsto_zero_iff_norm_tendsto_zero.mp hr.origin).eventually (gt_mem_nhds hp),(tendsto_zero_iff_norm_tendsto_zero.mp hb).eventually (gt_mem_nhds hp)] with i hs hi hk z hz
  apply hh
  rw [mem_ball,dist_zero_right,Prod.norm_def,norm_div,Complex.norm_real,Real.norm_of_nonneg hs.le]
  rw [Real.norm_eq_abs,smul_eq_mul,← div_eq_mul_inv] at hk
  exact max_lt hi ((div_le_div_of_nonneg_right hz hs.le).trans_lt ((le_abs_self _).trans_lt hk))

lemma fits {r : ℝ} (h : 0 < r) :
    ∀ᶠ b : ℝ in atTop, ∀ᶠ i in R.l, R.h i^b < s i * r := by
  filter_upwards [decay_of_cost hr.s_inv] with b hb
  filter_upwards [hr.s_pos,(tendsto_zero_iff_norm_tendsto_zero.mp hb).eventually (gt_mem_nhds h)] with i hs hi
  rw [Real.norm_eq_abs,smul_eq_mul,← div_eq_mul_inv] at hi
  rw [mul_comm,← div_lt_iff₀ hs]
  exact (le_abs_self _).trans_lt hi

lemma small_min (b : ℝ) :
    ∀ᶠ i in R.l, |m.bottom (p i) (s i)| < (R.h i ^ b)^2/2 := by
  filter_upwards [Isolate.small hr.bottom_flat (b*↑(2:ℕ)) (show (0:ℝ) < 1/2 by norm_num),
    R.pos] with i hi hp
  rw [Real.norm_eq_abs,Real.rpow_mul_natCast hp.le,one_div,inv_mul_eq_div] at hi
  exact hi
end Morse.Rates

end Corner.Germ
