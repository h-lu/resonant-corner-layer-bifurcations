module
public import Resonant.Germ.Evaluate

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜]
    {z : 𝕜} {x : E}

lemma shift (ν : ℕ → ℕ) (a : Series) (hz : ‖z‖ < 1) :
    eval ν a z = algebraMap ℝ 𝕜 (a (ν 0)) + z * eval (fun k => ν (k+1)) a z := by
  have h := (hasSum_nat_add_iff' (f := fun k => z^k * algebraMap ℝ 𝕜 (a (ν k)))
    (g := eval ν a z) 1).mpr (has ν a hz)
  have h' := (has (fun k => ν (k+1)) a hz).mul_left z
  simp only [Finset.range_one,Finset.sum_singleton,pow_zero,one_mul,pow_succ',
    mul_assoc] at h
  exact sub_eq_iff_eq_add'.mp (h.unique h')

lemma at_zero (ν : ℕ → ℕ) (a : Series) :
    eval ν a (0:𝕜) = algebraMap ℝ 𝕜 (a (ν 0)) := by
  rw [shift ν a (by simp : ‖(0:𝕜)‖ < 1),zero_mul,add_zero]

omit [NormedSpace ℝ E] in
lemma scale_small (r : ℝ) :
    ∀ᶠ z in 𝓝 (0 : E × ℝ), ‖z.2/r‖ < 1 :=
  (continuous_snd.continuousAt.div_const r).norm.eventually (gt_mem_nhds (by simp))

lemma divide {f : E × ℝ → ℝ} (h : AnalyticAt ℝ f 0) :
    ∃ g : E × ℝ → ℝ, AnalyticAt ℝ g 0 ∧
      ∀ᶠ z in 𝓝 (0 : E × ℝ), f z = f (z.1,0) + z.2 * g z := by
  obtain ⟨r,hr,a,ha,he⟩ := along h
  have hd : AnalyticAt ℝ (fun z : E × ℝ => z.2/r) 0 :=
    analyticAt_snd.div analyticAt_const hr.ne'
  refine ⟨fun z => eval (fun k => k+1) (a z.1) (z.2/r) / r,
    (joint (fun k => k+1) (a := a ∘ Prod.fst) (ha.comp (f := Prod.fst) (x := (0 : E × ℝ)) analyticAt_fst) hd (by simp)).div
      analyticAt_const hr.ne',?_⟩
  have hz : Tendsto (fun z : E × ℝ => (z.1,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds
  filter_upwards [he,hz.eventually he,scale_small r] with z hf hg ht
  have h₁ : eval id (a z.1) (z.2/r) = f z := (has id (a z.1) ht).unique hf
  have h₂ : eval id (a z.1) ((0:ℝ)/r) = f (z.1,0) :=
    (has id (a z.1) (by simp : ‖(0:ℝ)/r‖ < 1)).unique hg
  rw [← h₁,← h₂,zero_div,at_zero,shift _ _ ht]
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  rfl

end Corner.Germ
