module
public import Resonant.Variation.Descend

/-! The exact even and odd quotients. Each is analytic at zero, and
the odd quotient at zero is exactly one half of the level derivative. -/
@[expose] public noncomputable section
namespace Corner.Variation
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real ComplexConjugate
set_option autoImplicit false
variable {f : ℂ → ℂ} {x w : ℂ} {r R : ℝ}

structure Reality (f : ℂ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  hol : ∀ z, ‖z‖ < r → AnalyticAt ℂ f z
  sym : ∀ z, ‖z‖ < r → f (star z) = star (f z)

namespace Reality
variable (p : Reality f r)
include p

lemma slope : Reality (dslope f 0) r := by
  refine ⟨p.pos,fun z hz => (p.hol z hz).dslope 0,?_⟩
  have hf := p.sym 0 (by simpa using p.pos)
  rw [star_zero] at hf
  have h (z : ℂ) (hz : ‖z‖ < r) (hne : z ≠ 0) :
      dslope f 0 (star z) = star (dslope f 0 z) := by
    rw [dslope_of_ne _ (star_ne_zero.mpr hne),dslope_of_ne _ hne,slope_def_field,
      slope_def_field,p.sym z hz,star_div₀,star_sub,star_sub,star_zero,← hf]
  intro z hz
  by_cases hne : z = 0
  · subst z
    have hc := ((p.hol 0 hz).dslope 0).continuousAt
    have h' : ContinuousAt (fun z => dslope f 0 (star z)) 0 :=
      (show ContinuousAt (dslope f 0) (star (0:ℂ)) by rwa [star_zero]).comp continuousAt_id.star
    refine tendsto_nhds_unique_of_eventuallyEq (h'.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))) (hc.star.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) p.pos),self_mem_nhdsWithin] with z hz hn
    exact h z (by simpa using hz) hn
  · exact h z hz hne

end Reality

def paired (f : ℂ → ℂ) (z : ℂ) := (f z + f (-z)) / 2
def oddQ (f : ℂ → ℂ) (v : ℂ) := descend (paired (dslope f 0)) v / 2
def evenQ (f : ℂ → ℂ) := descend (paired (dslope (dslope f 0) 0))

lemma paired_even (f : ℂ → ℂ) : Function.Even (paired f) :=
  fun x => by simp only [paired,neg_neg,add_comm]

lemma Reality.pair (p : Reality f r) : Reality (descend (paired f)) (r^2) := by
  refine ⟨sq_pos_of_pos p.pos,fun _ h => descend_analytic (paired_even _) p.pos ?_ h,
    fun _ h => descend_star (paired_even _) p.pos ?_ h⟩
  · intro z hz
    have hn := (p.hol (-z) (by simpa)).comp (f := fun u => -u)
      (x := z) analyticAt_id.neg
    exact ((p.hol _ hz).add hn).div analyticAt_const (by norm_num)
  · intro z hz
    simp only [paired,← star_neg,p.sym z hz,p.sym (-z) (by simpa),star_div₀,star_add]
    simp

lemma Reality.odd (p : Reality f r) : Reality (oddQ f) (r^2) := by
  have h := p.slope.pair
  refine ⟨h.pos,fun z hz => (h.hol _ hz).div analyticAt_const (by norm_num),fun z hz => ?_⟩
  rw [oddQ,oddQ,h.sym z hz,star_div₀]; simp

lemma Reality.even (p : Reality f r) : Reality (evenQ f) (r^2) := p.slope.slope.pair

lemma odd_zero (f : ℂ → ℂ) : oddQ f 0 = deriv f 0 / 2 := by
  simp [oddQ,descend,paired,dslope_same]

lemma odd_diff (hf : f 0 = 0) (x : ℂ) :
    f x - f (-x) = 4 * x * oddQ f (x^2) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [oddQ,descend_sq (paired_even _),paired,dslope_of_ne _ hx,
    dslope_of_ne _ (neg_ne_zero.mpr hx),slope_def_field,slope_def_field,hf,sub_zero,sub_zero,sub_zero,sub_zero]
  field_simp
  ring

lemma split (hf : f 0 = 0) (x : ℂ) :
    f x = 2 * x * oddQ f (x^2) + x^2 * evenQ f (x^2) := by
  by_cases hx : x = 0
  · simp [hx,hf]
  rw [oddQ,evenQ,descend_sq (paired_even _),descend_sq (paired_even _)]
  simp only [paired,dslope_of_ne _ hx,dslope_of_ne _ (neg_ne_zero.mpr hx),slope_def_field,
    hf,sub_zero,dslope_same]
  field_simp
  ring

end Corner.Variation
