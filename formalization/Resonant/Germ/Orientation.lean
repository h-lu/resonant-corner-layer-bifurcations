module
public import Resonant.Germ.Morse

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open scoped ContDiff
variable {f : E × ℝ → ℝ}

omit [NormedSpace ℝ E] in
lemma dx_id (ha : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = t) : dx f 0 = 1 :=
  ((hasDerivAt_id' (0:ℝ)).congr_of_eventuallyEq ha).deriv

lemma convex_near (hf : ContDiffAt ℝ ω f 0) (h : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = t^2) :
    ∀ᶠ z in 𝓝 (0:E × ℝ), 0 < dx (dx f) z :=
  (dx_reg (dx_reg hf)).continuousAt.eventually
    (lt_mem_nhds (show 0 < dx (dx f) 0 by rw [dx_pos h]; norm_num))

namespace Morse
variable (m : Morse f)

def value (p : E) := minimum f m.c p

lemma reg (hf : ContDiffAt ℝ ω f 0) : ContDiffAt ℝ ω m.value 0 :=
  minimum_reg hf m.crit

lemma zero (h : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = t^2) : m.value 0 = 0 := by
  simp [value,minimum,m.crit.zero,h.self_of_nhds]

lemma origin : m.Y 0 = 0 := m.axis.self_of_nhds

lemma X_axis : ∀ᶠ t in 𝓝 (0:ℝ), m.X (0,t) = t := by
  have ht : Tendsto (fun t => ((0:E),t)) (𝓝 (0:ℝ)) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [m.axis,ht.eventually m.inv.left] with t h h'
  rwa [h] at h'

lemma orientation : ∀ᶠ z in 𝓝 (0:E × ℝ), 0 < dx m.Y z :=
  (dx_reg m.analytic).continuousAt.eventually
    (lt_mem_nhds (show 0 < dx m.Y 0 by rw [dx_id m.axis]; norm_num))

lemma Y_center : ∀ᶠ p in 𝓝 (0:E), m.Y (p,m.c p) = 0 := by
  have ht : Tendsto (fun p => (p,m.c p)) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds (m.crit.zero ▸ m.crit.reg.continuousAt.tendsto)
  filter_upwards [ht.eventually m.square] with p h
  exact sq_eq_zero_iff.mp (left_eq_add.mp h)

lemma X_center : ∀ᶠ p in 𝓝 (0:E), m.X (p,0) = m.c p := by
  have ht : Tendsto (fun p => (p,m.c p)) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds (m.crit.zero ▸ m.crit.reg.continuousAt.tendsto)
  filter_upwards [m.Y_center,ht.eventually m.inv.left] with p h h'
  rwa [h] at h'

lemma at_X : ∀ᶠ z in 𝓝 (0:E × ℝ), f (z.1,m.X z) = m.value z.1 + z.2^2 := by
  have ht : Tendsto (fun z => (z.1,m.X z)) (𝓝 0) (𝓝 (0:E × ℝ)) :=
    (continuous_fst.tendsto 0).prodMk_nhds
      (by simpa only [m.inv.zero] using m.inv.analytic.continuousAt.tendsto)
  filter_upwards [ht.eventually m.square,m.inv.right] with z h h'
  rwa [h'] at h

end Morse

end Corner.Germ
