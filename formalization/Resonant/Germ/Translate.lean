module
public import Resonant.Germ.Coefficients
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


variable {p : FormalMultilinearSeries ℝ E ℝ} {r C : ℝ} {v x : E}

omit [NormedSpace ℝ E] in
lemma inside (h : ‖x‖ < r) : (‖x‖₊ : ℝ≥0∞) < ENNReal.ofReal r := by
  rw [ENNReal.ofReal,ENNReal.coe_lt_coe,← NNReal.coe_lt_coe,Real.coe_toNNReal _ ((norm_nonneg _).trans h.le)]
  exact h

namespace Bound
variable (b : Bound p r C) (hv : ‖v‖ ≤ 1)
include b hv

lemma regular (hx : ‖x‖ < r) : AnalyticAt ℝ (b.seq hv).sum x :=
  FormalMultilinearSeries.analyticOnNhd x
    (mem_eball_zero_iff.mpr ((inside hx).trans_le (b.seq_radius hv)))

lemma read (hx : ‖x‖ < r) (k : ℕ) :
    (b.seq hv).sum x k = r^k * (p.changeOrigin x k fun _ => v) := by
  let π : Series →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ k
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ (fun _ => v)
  have h₁ := ((b.seq hv).hasSum (mem_eball_zero_iff.mpr
    ((inside hx).trans_le (b.seq_radius hv)))).map π π.continuous
  have h₂ := ((p.changeOriginSeries k).hasSum (mem_eball_zero_iff.mpr
    (((inside hx).trans b.rad).trans_le (p.le_changeOriginSeries_radius k)))).map A A.continuous
  exact h₁.unique (h₂.mul_left (r^k))

lemma expand (hx : ‖x‖ < r) {t : ℝ}
    (hm : (‖x‖₊ : ℝ≥0∞) + ‖t • v‖₊ < p.radius) :
    HasSum (fun k => (t/r)^k * (b.seq hv).sum x k) (p.sum (x + t • v)) := by
  have hb : t • v ∈ eball (0:E) (p.changeOrigin x).radius := by
    refine mem_eball_zero_iff.mpr (lt_of_lt_of_le ?_ p.changeOrigin_radius)
    rwa [lt_tsub_iff_right,add_comm]
  rw [← p.changeOrigin_eval hm]
  convert (p.changeOrigin x).hasSum hb using 1
  ext k
  rw [b.read hv hx,div_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ b.pos.ne'),
    ContinuousMultilinearMap.map_smul_univ _ (fun _ => t) (fun _ => v),Fin.prod_const,smul_eq_mul]
end Bound


lemma along {f : E × ℝ → ℝ} (h : AnalyticAt ℝ f 0) :
    ∃ r > (0:ℝ), ∃ a : E → Series, AnalyticAt ℝ a 0 ∧
      ∀ᶠ z in 𝓝 (0 : E × ℝ), HasSum (fun k => (z.2/r)^k * a z.1 k) (f z) := by
  obtain ⟨p,R,hf⟩ := h
  obtain ⟨r,C,hb⟩ := bound_at_zero hf.radius_pos
  let v : E × ℝ := (0,1)
  have hv : ‖v‖ ≤ 1 := by simp [v,Prod.norm_def]
  let M : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
  refine ⟨r,hb.pos,(hb.seq hv).sum ∘ M,?_,?_⟩
  · exact (hb.regular hv (x := M 0) (by rw [map_zero,norm_zero]; exact hb.pos)).comp (M.analyticAt 0)
  have hn : Tendsto (fun z : E × ℝ => M z.1) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (M.continuous.comp continuous_fst).tendsto (0:E × ℝ)
  have hh : Tendsto (fun z : E × ℝ => (‖M z.1‖₊ : ℝ≥0∞) + ‖z.2 • v‖₊) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun z : E × ℝ => (‖M z.1‖₊ : ℝ≥0∞) + ‖z.2 • v‖₊) by
      fun_prop).tendsto 0
  filter_upwards [hn.norm.eventually (gt_mem_nhds (by simpa using hb.pos : ‖(0:E × ℝ)‖ < r)),
    hh.eventually (gt_mem_nhds hf.radius_pos),eball_mem_nhds (0:E × ℝ) hf.r_pos] with z h₁ h₂ h₃
  have he : f z = p.sum z := by simpa only [zero_add] using hf.sum h₃
  have hm : M z.1 + z.2 • v = z := by ext <;> simp [M,v]
  rw [he]
  simpa only [hm,Function.comp_apply] using hb.expand hv (x := M z.1) (t := z.2) h₁ h₂

end Corner.Germ
