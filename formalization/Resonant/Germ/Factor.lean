module
public import Resonant.Germ.Critical

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open scoped ContDiff
variable {f g : E × ℝ → ℝ} {x : E} {y : ℝ} {c : E → ℝ}

def moved (f : E × ℝ → ℝ) (c : E → ℝ) (z : E × ℝ) := f (z.1,c z.1+z.2)
def minimum (f : E × ℝ → ℝ) (c : E → ℝ) (p : E) := f (p,c p)

lemma moved_reg (hf : ContDiffAt ℝ ω f 0) (hc : Critical f c) :
    ContDiffAt ℝ ω (moved f c) 0 := by
  have h : ContDiffAt ℝ ω (fun z : E × ℝ => (z.1,c z.1+z.2)) 0 :=
    contDiffAt_fst.prodMk ((hc.reg.comp (f := Prod.fst) 0 contDiffAt_fst).add contDiffAt_snd)
  exact ContDiffAt.comp 0 (by simpa [hc.zero,show ((0:E),(0:ℝ)) = 0 from rfl] using hf) h

lemma minimum_reg (hf : ContDiffAt ℝ ω f 0) (hc : Critical f c) :
    ContDiffAt ℝ ω (minimum f c) 0 :=
  ContDiffAt.comp (g := f) (f := fun x => (x,c x)) 0
    (by rw [hc.zero]; exact hf) (contDiffAt_id.prodMk hc.reg)

lemma moved_slope (hf : ContDiffAt ℝ ω f 0) (hc : Critical f c) :
    ∀ᶠ x in 𝓝 (0:E), dx (moved f c) (x,0) = 0 := by
  have h₀ : Tendsto (fun x => (x,c x)) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds (hc.zero ▸ hc.reg.continuousAt.tendsto)
  filter_upwards [hc.critical,h₀.eventually (hf.eventually (by simp))] with x hx hs
  have hd : HasDerivAt (fun t => f (x,t)) 0 (c x + 0) := by
    rw [add_zero,← hx]
    exact ((x_smooth hs).differentiableAt (by simp)).hasDerivAt
  have hm := hd.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add (c x))
  rw [zero_mul] at hm
  exact hm.deriv

lemma zero_at_axis (hg : ContDiffAt ℝ ω g 0)
    (he : ∀ᶠ z in 𝓝 (0 : E × ℝ), f z = f (z.1,0) + z.2 * g z)
    (hd : ∀ᶠ x in 𝓝 (0:E), dx f (x,0) = 0) :
    ∀ᶠ x in 𝓝 (0:E), g (x,0) = 0 := by
  have hz : Tendsto (fun x : E => (x,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hd,hz.eventually (hg.eventually (by simp)),
    hz.eventually he.eventually_nhds] with x hx hs h
  have he' : (fun t => f (x,t)) =ᶠ[𝓝 (0:ℝ)] fun t => f (x,0) + t*g (x,t) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h
  have h₁ := (((hasDerivAt_id' (0:ℝ)).mul
    ((x_smooth hs).differentiableAt (by simp)).hasDerivAt).const_add (f (x,0))).congr_of_eventuallyEq he'
  rw [one_mul,zero_mul,add_zero] at h₁
  exact h₁.deriv.symm.trans hx

lemma critical_factor (hf : ContDiffAt ℝ ω f 0) (hc : Critical f c) :
    ∃ g : E × ℝ → ℝ, ContDiffAt ℝ ω g 0 ∧
      ∀ᶠ z in 𝓝 (0:E × ℝ), moved f c z = minimum f c z.1 + z.2^2 * g z := by
  obtain ⟨a,ha,he⟩ := divide (moved_reg hf hc).analyticAt
  obtain ⟨g,hg,hh⟩ := divide ha
  have hh' := zero_at_axis ha.contDiffAt he (moved_slope hf hc)
  refine ⟨g,hg.contDiffAt,?_⟩
  filter_upwards [he,hh,(continuous_fst.tendsto (0:E × ℝ)).eventually hh'] with z h₁ h₂ h₃
  rw [h₁,h₂,h₃,zero_add,← mul_assoc,← sq]
  simp only [moved,minimum,add_zero]

lemma unit_factor (hc : Critical f c) (h : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = t^2)
    (hg : ContDiffAt ℝ ω g 0)
    (he : ∀ᶠ z in 𝓝 (0:E × ℝ), moved f c z = minimum f c z.1 + z.2^2 * g z) : g 0 = 1 := by
  have ht : Tendsto (fun t => ((0:E),t)) (𝓝[≠] (0:ℝ)) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have hz : f (0,0) = 0 := h.self_of_nhds.trans (by norm_num)
  apply tendsto_nhds_unique_of_eventuallyEq (hg.continuousAt.tendsto.comp ht)
    (tendsto_const_nhds (x := (1:ℝ)))
  filter_upwards [ht.eventually he,h.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin]
    with t ha hb hne
  simp only [moved,minimum,hc.zero,zero_add,hz,hb] at ha
  exact mul_left_cancel₀ (pow_ne_zero 2 (show t ≠ 0 from hne)) (ha.symm.trans (mul_one _).symm)

end Corner.Germ
