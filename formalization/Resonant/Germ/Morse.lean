module
public import Resonant.Germ.Factor
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open scoped ContDiff
variable {f g : E × ℝ → ℝ} {c : E → ℝ}

structure Morse (f : E × ℝ → ℝ) where
  c : E → ℝ
  crit : Critical f c
  Y : E × ℝ → ℝ
  analytic : ContDiffAt ℝ ω Y 0
  axis : ∀ᶠ t in 𝓝 (0:ℝ), Y (0,t) = t
  X : E × ℝ → ℝ
  inv : Inverse Y X
  square : ∀ᶠ z in 𝓝 (0 : E × ℝ), f z = minimum f c z.1 + (Y z)^2

lemma axis_factor (hc : Critical f c) (h : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = t^2)
    (hg : ContDiffAt ℝ ω g 0)
    (he : ∀ᶠ z in 𝓝 (0:E × ℝ), moved f c z = minimum f c z.1 + z.2^2 * g z) :
    ∀ᶠ t in 𝓝 (0:ℝ), g (0,t) = 1 := by
  have ht : Tendsto (fun t => ((0:E),t)) (𝓝 (0:ℝ)) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hz : f (0,0) = 0 := h.self_of_nhds.trans (by norm_num)
  filter_upwards [ht.eventually he,h] with t ha hb
  by_cases hn : t = 0
  · subst t; exact unit_factor hc h hg he
  simp only [moved,minimum,hc.zero,zero_add,hz,hb] at ha
  exact mul_left_cancel₀ (pow_ne_zero 2 hn) (ha.symm.trans (mul_one _).symm)

lemma morse [CompleteSpace E] (hf : ContDiffAt ℝ ω f 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = t^2) : Nonempty (Morse f) := by
  obtain ⟨c,hc⟩ := critical hf h
  obtain ⟨g,hg,he⟩ := critical_factor hf hc
  let T := fun z : E × ℝ => (z.1,z.2 - c z.1)
  have hT : ContDiffAt ℝ ω T 0 :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub (hc.reg.comp (f := Prod.fst) 0 contDiffAt_fst))
  have h₀ : T 0 = 0 := by simp [T,hc.zero]
  have hg₀ := unit_factor hc h hg he
  let Y := fun z => (T z).2 * Real.sqrt (g (T z))
  have hY : ContDiffAt ℝ ω Y 0 := hT.snd.mul (ContDiffAt.comp (g := fun z => Real.sqrt (g z))
    0 (by rw [h₀]; exact hg.sqrt (hg₀ ▸ one_ne_zero)) hT)
  have ha : ∀ᶠ t in 𝓝 (0:ℝ), Y (0,t) = t := by
    filter_upwards [axis_factor hc h hg he] with t ht
    simp [Y,T,hc.zero,ht]
  obtain ⟨X,hX⟩ := inverse hY ha
  refine ⟨⟨c,hc,Y,hY,ha,X,hX,?_⟩⟩
  have ht : Tendsto T (𝓝 0) (𝓝 0) := by simpa only [h₀] using hT.continuousAt.tendsto
  have hp := hg.continuousAt.eventually (lt_mem_nhds (show 0 < g 0 by rw [hg₀]; norm_num))
  filter_upwards [ht.eventually he,ht.eventually hp] with z hz hz'
  unfold Y
  rw [mul_pow,Real.sq_sqrt (le_of_lt hz')]
  simpa only [moved,T,add_sub_cancel] using hz

end Corner.Germ
