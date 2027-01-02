module
public import Resonant.Germ.Small
public import Resonant.Germ.Strip

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open scoped ContDiff
open Away Isolate RankOne
namespace Morse
variable {ι : Type} {R : Regime ι} {p : ι → E} {a s : ι → ℝ} {f : E × ℝ → ℝ} {m : Morse f}

def fiber (m : Morse f) (p : E) (s : ℝ) := {y : ℝ | y^2 = -m.bottom p s}
def along (R : Regime ι) (m : Morse f) (p : ι → E) (s : ι → ℝ) :=
  across R (fun i => m.fiber (p i) (s i))

lemma along_fst (R : Regime ι) (m : Morse f) (p : ι → E) (s : ι → ℝ) :
    Tendsto Prod.fst (along R m p s).l R.l := range_fst R _

lemma along_eq : ∀ᶠ i in (along R m p s).l, i.2^2 = -m.bottom (p i.1) (s i.1) :=
  over_iff.mpr (Eventually.of_forall fun _ _ hy => hy)

lemma lifted {F : Type} [NormedAddCommGroup F] {u : ι → F} {b : Bool}
    (hu : Cost R b u) (m : Morse f) (p : ι → E) (s : ι → ℝ) :
    Cost (along R m p s) b (fun i => u i.1) :=
  pull hu (along_fst R m p s) (fun _ => rfl)

structure Rates (R : Regime ι) (m : Morse f) (p : ι → E) (a s : ι → ℝ) : Prop where
  origin : Tendsto p R.l (𝓝 0)
  min : Cost R true (fun i => m.value (p i))
  critical : Cost R true (fun i => m.c (p i))
  a_pos : ∀ᶠ i in R.l, 0 < a i
  s_pos : ∀ᶠ i in R.l, 0 < s i
  a_poly : Cost R false a
  s_poly : Cost R false s
  a_inv : Cost R false (fun i => (a i)⁻¹)
  s_inv : Cost R false (fun i => (s i)⁻¹)

namespace Rates
variable (hr : Rates R m p a s)
include hr

lemma bottom_flat : Cost R true (fun i => m.bottom (p i) (s i)) :=
  hr.min.mul_left (poly_pow hr.s_poly 2)

lemma center_flat : Cost R true (fun i => m.center (p i) (a i)) :=
  hr.critical.mul_left hr.a_poly

lemma root_flat : Cost (along R m p s) true Prod.snd :=
  flat_square (lifted hr.bottom_flat m p s) along_eq

lemma normalized_flat : Cost (along R m p s) true (fun i => i.2/s i.1) :=
  cost_div hr.root_flat (lifted hr.s_inv m p s)

lemma inverse_zero : Tendsto (fun i => (p i.1,i.2/s i.1)) (along R m p s).l (𝓝 0) :=
  (hr.origin.comp (along_fst R m p s)).prodMk_nhds (flat_zero hr.normalized_flat)

lemma back_flat : Cost (along R m p s) true (fun i => m.back (p i.1) (a i.1) (s i.1) i.2) := by
  have h₁ := hr.origin.comp (along_fst R m p s)
  have h₂ : Tendsto (fun i => (p i.1,(0:ℝ))) (along R m p s).l (𝓝 0) :=
    h₁.prodMk_nhds tendsto_const_nhds
  have h₃ := flat_comp m.inv.analytic hr.inverse_zero h₂
    (((Cost.zero (Y := E) _ true).prod hr.normalized_flat).congr
      (Eventually.of_forall fun i => Prod.ext (sub_self _) (sub_zero _)))
  refine ((h₃.add (lifted hr.critical m p s)).mul_left (lifted hr.a_poly m p s)).congr ?_
  filter_upwards [h₁.eventually m.X_center] with i hi
  simp only [Function.comp_apply] at hi
  simp only [back,hi,sub_add_cancel]

lemma finite (T : ℝ) : ∀ᶠ i in R.l, |m.center (p i) (a i)| < R.h i ^ T ∧
    ∀ y ∈ m.fiber (p i) (s i), |m.back (p i) (a i) (s i) y| < R.h i^T ∧
      m.Y (p i,m.X (p i,y/s i)) = y/s i := by
  have hb := (Isolate.small hr.back_flat T one_pos).and (hr.inverse_zero.eventually m.inv.right)
  simp only [one_mul,Real.norm_eq_abs] at hb
  have hc := Isolate.small hr.center_flat T one_pos
  simp only [one_mul,Real.norm_eq_abs] at hc
  exact hc.and (over_iff.mp hb)

lemma direct_zero : Tendsto (fun i : ι × ℝ => (p i.1,i.2/a i.1)) (narrow R).l (𝓝 0) :=
  (hr.origin.comp (shrink_fst R)).prodMk_nhds
    (flat_zero (cost_div (narrow_var R) (narrowed hr.a_inv)))

lemma strips (hf : ContDiffAt ℝ ω f 0) (hh : ∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = t^2)
    {g : ι → ℝ → ℝ}
    (hg : ∀ᶠ i in (narrow R).l, g i.1 i.2 = (s i.1)^2 * f (p i.1,i.2/a i.1)) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ i in R.l, m.Strip (p i) (a i) (s i) (R.h i^T) (g i) := by
  filter_upwards [narrow_iff.mp (hr.direct_zero.eventually (m.direct hf hh)),
    narrow_iff.mp hg] with T hd he
  filter_upwards [boxes_iff.mp hd,boxes_iff.mp he,hr.a_pos,hr.s_pos,
    hr.origin.eventually m.X_center,hr.finite T] with i hd he ha hs hc hr'
  exact ⟨ha,hs,hd,he,hr'.1,hc,hr'.2⟩
end Rates
end Morse

end Corner.Germ
