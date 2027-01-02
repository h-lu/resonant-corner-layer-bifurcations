module
public import Resonant.AngularLimit.Law
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public noncomputable section
namespace Corner.ArcTest
open Set Filter Topology Metric MeasureTheory TopologicalSpace 
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open Meridian (positive)
open AngularCut AngularLimit
variable {d g φ : ℝ → ℂ} {F G : Line}
  {a b c x y z t r s l m p q ε δ C L R T : ℝ} {u : ℂ}

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → Y}

def wrap (f : ℝ → Y) := f ∘ toIcoMod positive 0

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
lemma periodic (f : ℝ → Y) : Function.Periodic (wrap f) period :=
  (toIcoMod_periodic positive 0).comp _

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
lemma interior_eq (f : ℝ → Y) (hx : x ∈ Ico 0 period) : wrap f x = f x := by
  rw [wrap,Function.comp_apply,(toIcoMod_eq_self positive).mpr (by simpa using hx)]

omit [NormedSpace ℝ Y] in
lemma wraps (ha : 0 < a) (hb : b < period) (hab : a < b)
    (hz : ∀ x, x ∉ Icc a b → f x = 0) (hx : x ∈ arc) :
    wrap f =ᶠ[𝓝 x] f := by
  filter_upwards [Ioo_mem_nhds (show b - period < x by linarith [hx.1])
    (show x < a + period by linarith [hx.2])] with y hy
  rcases lt_or_ge y 0 with h|h
  · rw [← periodic f y,interior_eq _ ⟨by linarith [hy.1],by linarith⟩,
      hz _ (fun he => by linarith [he.2,hy.1]),hz y (fun he => by linarith [he.1])]
  rcases lt_or_ge y period with h₁|h₁
  · exact interior_eq _ ⟨h,h₁⟩
  rw [← (periodic f).sub_eq y,interior_eq _ ⟨by linarith,by linarith [hy.2]⟩,
    hz _ (fun he => by linarith [he.1,hy.2]),hz y (fun he => by linarith [he.2])]

lemma smooth (ha : 0 < a) (hb : b < period) (hab : a < b)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ x, x ∉ Icc a b → f x = 0) :
    ContDiff ℝ ∞ (wrap f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let j := toIcoDiv positive 0 x
  have hx : x - j • period ∈ arc := Ico_subset_Icc_self (toIcoMod_mem_Ico' positive x)
  have ht := (hf.contDiffAt (x := x-j • period)).congr_of_eventuallyEq (wraps ha hb hab hz hx)
  have he : wrap f = wrap f ∘ (fun y => y - j • period) :=
    funext fun y => ((periodic f).sub_zsmul_eq j).symm
  rw [he]
  exact ht.comp x (contDiffAt_id.sub contDiffAt_const)

end

end Corner.ArcTest
