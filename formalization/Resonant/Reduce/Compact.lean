module
public import Resonant.Reduce.Inverse
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}



lemma compact_ratio (S : Set (X B)) (hs : IsCompact S) (ha : 0 < a) :
    ∃ C > 0, ∀ x ∈ S, ‖x‖ ≤ a + C * ‖emb B x‖ := by
  let K := S ∩ {x | a ≤ ‖x‖}
  have hk : IsCompact K := hs.inter_right (isClosed_le continuous_const continuous_norm)
  have hn (x) (hx : x ∈ K) : 0 < ‖emb B x‖ := by
    apply norm_pos_iff.mpr
    intro he
    have hz := emb_inj B (he.trans (map_zero _).symm)
    exact ha.not_ge (by simpa [hz] using (show a ≤ ‖x‖ from hx.2))
  have ht : ContinuousOn (fun x => ‖x‖ / ‖emb B x‖) K :=
    continuous_norm.continuousOn.div (emb B).continuous.norm.continuousOn fun _ h => (hn _ h).ne'
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn ht
  refine ⟨|M|+1,by positivity,fun x hx => ?_⟩
  by_cases h : a ≤ ‖x‖
  · have hi : x ∈ K := ⟨hx,h⟩
    have he : ‖x‖ / ‖emb B x‖ ≤ |M|+1 :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
        ((hM x hi).trans (by linarith [le_abs_self M])))
    exact ((div_le_iff₀ (hn x hi)).mp he).trans (le_add_of_nonneg_left ha.le)
  exact (not_le.mp h).le.trans (le_add_of_nonneg_right (by positivity))

lemma interpolate {K : X B →L[ℝ] X B} (hk : IsCompactOperator K) (a : ℝ) :
    ∃ C > 0, ∀ (u : X B) (r : ℝ), 0 ≤ r → ‖u‖ ≤ a*r →
      ‖K u‖ ≤ r/2 + C * ‖emb B (K u)‖ := by
  obtain ⟨S,hS,hs⟩ := hk.image_closedBall_subset_compact (f := K.toLinearMap) a
  obtain ⟨C,hC,hc⟩ := compact_ratio S hS (by norm_num : (0:ℝ) < 1/2)
  refine ⟨C,hC,fun u r hr hu => ?_⟩
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [mul_zero] at hu
    simp [norm_eq_zero.mp (le_antisymm hu (norm_nonneg _))]
  have he : r⁻¹ • u ∈ closedBall (0:X B) a := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),
      inv_mul_eq_div,div_le_iff₀ h]
    exact hu
  have hi := hc (K (r⁻¹ • u)) (hs ⟨_,he,rfl⟩)
  rw [map_smul,map_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h)] at hi
  field_simp at hi
  linarith

def measure (B : Base N) (c : ℝ) (u : X B) := ‖u‖ + c * ‖emb B u‖

lemma measure_upper (hc : 0 ≤ c) (u : X B) :
    measure B c u ≤ (1+c*‖emb B‖)*‖u‖ := by
  rw [measure,add_mul,one_mul,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((emb B).le_opNorm u) hc)

lemma contract_iterate {F : X B → X B} (hc : 0 ≤ c)
    (hF : ∀ u v, measure B c (F u - F v) ≤ (3/4:ℝ)*measure B c (u-v)) :
    ∃ u, F u = u := by
  have H (u v : X B) (n : ℕ) :
      measure B c (F^[n] u - F^[n] v) ≤ (3/4:ℝ)^n*measure B c (u-v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (hF ..).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < (1+c*‖emb B‖)⁻¹ by positivity)
    (show (3/4:ℝ) < 1 by norm_num)
  let K : ℝ≥0 := ⟨(3/4)^n*(1+c*‖emb B‖),by positivity⟩
  have hk : ContractingWith K F^[n] := by
    refine ⟨NNReal.coe_lt_one.mp ?_,lipschitzWith_iff_norm_sub_le.mpr fun u v => ?_⟩
    · rw [← one_div,lt_div_iff₀ (by positivity)] at hn
      exact hn
    · refine (show ‖F^[n] u - F^[n] v‖ ≤ measure B c (F^[n] u - F^[n] v) from
        le_add_of_nonneg_right (by positivity)).trans ((H u v n).trans ?_)
      exact (mul_le_mul_of_nonneg_left (measure_upper hc (u-v))
        (by positivity : 0 ≤ (3/4:ℝ)^n)).trans_eq (mul_assoc _ _ _).symm
  exact ⟨_,hk.isFixedPt_fixedPoint_iterate⟩



lemma mixed_fixed {F : X B → X B} {K : X B →L[ℝ] X B} (hk : IsCompactOperator K)
    (hL : ∀ u v, ∃ p, ‖p‖ ≤ a * ‖u-v‖ ∧ F u - F v = K p)
    (hF : ∀ u v, ‖emb B (F u - F v)‖ ≤ ‖emb B (u-v)‖/2) :
    ∃! u, F u = u := by
  obtain ⟨C,hC,hc⟩ := interpolate hk a
  have hm (u v) : measure B (2*C) (F u - F v) ≤ (3/4:ℝ)*measure B (2*C) (u-v) := by
    obtain ⟨p,hp,he⟩ := hL u v
    have hl := hc p _ (norm_nonneg _) hp
    rw [← he] at hl
    unfold measure
    linarith [mul_le_mul_of_nonneg_left (hF u v) hC.le,norm_nonneg (u-v)]
  obtain ⟨u,hu⟩ := contract_iterate (by positivity : 0 ≤ 2*C) hm
  refine ⟨u,hu,fun v hv => ?_⟩
  have hi := hF v u
  rw [hu,hv] at hi
  have he := norm_eq_zero.mp (le_antisymm (by linarith : ‖emb B (v-u)‖ ≤ 0) (norm_nonneg _))
  exact sub_eq_zero.mp (emb_inj B (he.trans (map_zero _).symm))

end Corner.Reduce

