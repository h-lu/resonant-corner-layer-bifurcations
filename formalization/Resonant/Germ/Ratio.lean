module
public import Resonant.Germ.Disk
public import Resonant.Germ.Orientation

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open scoped ContDiff
variable {f : E × ℝ → ℝ}

namespace Expansion
variable (e : Expansion f)

def ratio (z : E × ℝ) :=
  (eval (fun k => k+1) (e.coeff z.1) (z.2/e.r) : ℝ) / e.r

lemma ratio_reg : ContDiffAt ℝ ω e.ratio 0 := by
  have hd : AnalyticAt ℝ (fun z : E × ℝ => z.2/e.r) 0 :=
    analyticAt_snd.div analyticAt_const e.pos.ne'
  exact ((joint (fun k => k+1)
    (e.regular.comp (f := Prod.fst) (x := (0:E × ℝ)) analyticAt_fst) hd
    (by simp)).div analyticAt_const e.pos.ne').contDiffAt

lemma decompose : ∀ᶠ z in 𝓝 (0:E × ℝ), f z = f (z.1,0) + z.2 * e.ratio z := by
  have ht : Tendsto (fun z : E × ℝ => (z.1,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds
  filter_upwards [e.agree,ht.eventually e.agree,scale_small e.r] with z hz h₀ hs
  rw [← hz,← h₀,zero_div,at_zero,shift _ _ hs,ratio,div_mul_eq_mul_div,← mul_div_assoc]
  rfl

lemma slope : ∀ᶠ x in 𝓝 (0:E), dx f (x,0) = e.ratio (x,0) := by
  have ht : Tendsto (fun x : E => (x,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually e.decompose.eventually_nhds,
    ht.eventually (e.ratio_reg.eventually (by simp))] with x he hg
  have hd := (x_smooth hg).differentiableAt (by simp)
  have h := (((hasDerivAt_id' (0:ℝ)).fun_mul hd.hasDerivAt).const_add
    (f (x,0))).congr_of_eventuallyEq
      ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he)
  rw [one_mul,zero_mul,add_zero] at h
  exact h.deriv

lemma ratio_at (x : E) : e.ratio (x,0) = 2 * e.realOdd x 0 := by
  simp only [ratio,realOdd,zero_div,at_zero,Nat.mul_zero,Nat.zero_add]
  field_simp

lemma initial (h : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = 2*t) :
    e.ratio 0 = 2 ∧ e.realOdd 0 0 = 1 := by
  have hd : HasDerivAt (fun t => f (0,t)) 2 0 := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ h
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul 2
  have he : e.ratio (0,0) = 2 := e.slope.self_of_nhds.symm.trans hd.deriv
  exact ⟨he,by linarith [e.ratio_at 0]⟩

lemma relative (h : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = 2*t)
    (hz : ∀ᶠ p in 𝓝 (0:E), f (p,0) = 0) :
    ∀ᶠ z in 𝓝 (0:E × ℝ), f z = z.2 * e.ratio z ∧ 0 < e.ratio z := by
  have h₀ : 0 < e.ratio 0 := by rw [(e.initial h).1]; norm_num
  filter_upwards [e.decompose,(continuous_fst.tendsto 0).eventually hz,
    e.ratio_reg.continuousAt.eventually (lt_mem_nhds h₀)] with z he hz' hp
  exact ⟨by rw [he,hz',zero_add],hp⟩
end Expansion

end Corner.Germ
