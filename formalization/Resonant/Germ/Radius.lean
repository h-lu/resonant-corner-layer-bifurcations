module
public import Mathlib.Analysis.Analytic.ChangeOrigin

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


variable {p : FormalMultilinearSeries ℝ E ℝ}

lemma translate_bound (p : FormalMultilinearSeries ℝ E ℝ) (k l : ℕ) :
    ‖p.changeOriginSeries k l‖ ≤ 2^(k+l) * ‖p (k+l)‖ := by
  let I := {s : Finset (Fin (k+l)) // s.card = l}
  have hn : Fintype.card I ≤ 2^(k+l) := by
    simpa [I,Fintype.card_finset] using Fintype.card_le_of_injective
      (Subtype.val : I → Finset (Fin (k+l))) Subtype.val_injective
  have he := p.nnNorm_changeOriginSeries_le_tsum k l
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  have hq := he.trans (mul_le_mul_of_nonneg_right
    (show (Fintype.card I : ℝ≥0) ≤ 2^(k+l) by exact_mod_cast hn) (by positivity))
  exact_mod_cast hq

structure Bound (p : FormalMultilinearSeries ℝ E ℝ) (r C : ℝ) : Prop where
  pos : 0 < r
  nonneg : 0 ≤ C
  rad : ENNReal.ofReal r < p.radius
  bound : ∀ k l, ‖p.changeOriginSeries k l‖ * r^k ≤ C / r^l

lemma bound_at_zero (h : 0 < p.radius) : ∃ r C, Bound p r C := by
  obtain ⟨r,hr,hp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hs := p.summable_norm_mul_pow hp
  let C := ∑' n, ‖p n‖ * (r:ℝ)^n
  have h₀ : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨r/2,C,by positivity,tsum_nonneg (fun _ => by positivity),?_,?_⟩
  · exact lt_of_le_of_lt ((ENNReal.ofReal_le_ofReal (half_le_self h₀.le)).trans_eq
      ENNReal.ofReal_coe_nnreal) hp
  intro k l
  rw [le_div_iff₀ (by positivity : 0 < ((r:ℝ)/2)^l),mul_assoc,← pow_add]
  refine (mul_le_mul_of_nonneg_right (translate_bound p k l) (by positivity)).trans ?_
  rw [div_pow,mul_comm ((2 : ℝ)^(k+l)),mul_assoc,mul_div_cancel₀ _ (by positivity)]
  exact hs.le_tsum _ (fun _ _ => by positivity)

end Corner.Germ
