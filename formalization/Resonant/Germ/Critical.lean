module
public import Resonant.Germ.Inverse
public import Resonant.Germ.Division
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open scoped ContDiff
variable {f : E × ℝ → ℝ} {x : E} {y : ℝ} {c : E → ℝ}

def dx (f : E × ℝ → ℝ) (z : E × ℝ) := deriv (fun t => f (z.1,t)) z.2

lemma x_smooth {m : ℕ∞ω} (h : ContDiffAt ℝ m f (x,y)) :
    ContDiffAt ℝ m (fun t => f (x,t)) y :=
  h.comp (f := fun t => (x,t)) y (contDiffAt_const.prodMk contDiffAt_id)

lemma dx_smooth {m : ℕ∞ω} {z : E × ℝ} (h : ContDiffAt ℝ (m+1) f z) :
    ContDiffAt ℝ m (dx f) z := by
  have hh : ContDiffAt ℝ (m+1)
      (Function.uncurry (fun p : E × ℝ => fun t => f (p.1,t))) (z,z.2) :=
    h.comp (f := fun w : (E × ℝ) × ℝ => (w.1.1,w.2)) (z,z.2)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (hh.fderiv (g := Prod.snd) (m := m) contDiffAt_snd le_rfl).clm_apply contDiffAt_const

lemma dx_reg {z : E × ℝ} (h : ContDiffAt ℝ ω f z) : ContDiffAt ℝ ω (dx f) z :=
  dx_smooth (by simpa)

omit [NormedSpace ℝ E] in
lemma slope_square (h : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = t^2) :
    ∀ᶠ t in 𝓝 (0:ℝ), dx f (0,t) = 2*t := by
  filter_upwards [eventually_eventually_nhds.mpr h] with t ht
  have hd : HasDerivAt (fun r => f (0,r)) (2*t) t := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ ht
    simpa using! (hasDerivAt_id' t).pow 2
  exact hd.deriv

omit [NormedSpace ℝ E] in
lemma dx_pos (h : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = t^2) : dx (dx f) 0 = 2 := by
  have hh : HasDerivAt (fun t => dx f (0,t)) 2 0 := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (slope_square h)
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul 2
  exact hh.deriv

structure Critical (f : E × ℝ → ℝ) (c : E → ℝ) : Prop where
  zero : c 0 = 0
  reg : ContDiffAt ℝ ω c 0
  critical : ∀ᶠ x in 𝓝 (0:E), dx f (x,c x) = 0
  unique : ∀ᶠ z in 𝓝 (0:E × ℝ), dx f z = 0 → c z.1 = z.2

lemma critical [CompleteSpace E] (hf : ContDiffAt ℝ ω f 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = t^2) : ∃ c, Critical f c := by
  let F := fun z => dx f z / 2
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), F (0,t) = t := (slope_square h).mono
    fun _ hi => by unfold F; rw [hi,mul_div_cancel_left₀ _ two_ne_zero]
  obtain ⟨g,hg⟩ := inverse (F := F)
    ((dx_reg hf).div contDiffAt_const two_ne_zero) ht
  refine ⟨fun x => g (x,0),hg.zero,hg.analytic.comp (f := fun x : E => (x,0)) 0
    (contDiffAt_id.prodMk contDiffAt_const),?_,?_⟩
  · have ho : Tendsto (fun x : E => (x,(0:ℝ))) (𝓝 0) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ho.eventually hg.right] with x hx
    exact (div_eq_zero_iff.mp hx).resolve_right two_ne_zero
  filter_upwards [hg.left] with z hz hx
  rwa [show F z = 0 by unfold F; rw [hx,zero_div]] at hz

end Corner.Germ
