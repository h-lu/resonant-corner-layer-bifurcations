module
public import Resonant.Lens.Interior

@[expose] public noncomputable section
namespace Corner.Lens
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Gauge OuterPath
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}
variable {b : ι → Probe M} {p₀ : Probe M} {f g u w : Piece N}


def pde (f : Piece N) : Piece N := fun a D h => F a.d h (f a D h)
def normalize (f : Piece N) : Piece N := fun a D h x => f a D h x / h^2

lemma Same.resid (h : Same b f g) : Same b (residualOf f) (residualOf g) := by
  intro i
  filter_upwards [(h i).eventuallyEq_nhds] with z hz
  let a := (b i).c.run z.2.1
  let D := (b i).D
  have he : f a D z.1 =ᶠ[𝓝 z.2.2] g a D z.1 :=
    hz.comp_tendsto (continuousAt_const.prodMk_nhds
      (continuousAt_const.prodMk_nhds continuousAt_id))
  change residual a.d (f a D) z.1 z.2.2 = residual a.d (g a D) z.1 z.2.2
  rw [residual,residual,F,F,Lap,Lap,(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds,
    he.eq_of_nhds]

namespace Cost
lemma mean (b : ι → Probe M) (hl : 0 ≤ L) : Cost b L 0 (fixedField meanField) :=
  slow (mean_seen _) hl
lemma gap (b : ι → Probe M) (hl : 0 ≤ L) : Cost b L 0 (fixedField gapField) :=
  slow (gap_seen _) hl

lemma nearby (h : Cost b L A f) (i : ι) : ∀ᶠ z in 𝓝 (b i).loc,
    ContDiffAt ℝ 2 (f ((b i).c.run z.2.1) (b i).D z.1) z.2.2 := by
  filter_upwards [((h.smooth i).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).eventually (by simp)]
    with z hz
  exact hz.comp (f := fun y => (z.1,z.2.1,y)) z.2.2
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

lemma normalized (h : Cost b L A f) : Cost b L (A-2) (normalize f) := by
  refine (h.times (power b L (-2)) (by linarith : A-2 ≤ A+ -2)).congr (Same.positive ?_)
  intro p z hz
  simp [Probe.read,normalize,realPower,Real.rpow_neg hz.le,div_eq_mul_inv]

lemma equation (h : Cost b L 0 f) (hl : 0 ≤ L) (hL : L ≤ expo) :
    Cost b L 0 (pde f) := by
  have hd := (nat b L 3).neg.times h.lap (C := 0) (by unfold expo at hL; norm_num; linarith)
  have hp := ((h.sub (mean b hl)).pow 2).lower (B := 0) (by simp)
  have hq := ((gap b hl).pow 2).lower (B := 0) (by simp)
  exact (hd.add hp).sub hq

lemma perturb (hf : Cost b L 0 f) (hg : Cost b L 0 g)
    (hl : 0 ≤ L) (hL : L ≤ expo) (he : Cost b L A (g-f)) :
    Cost b L (A-2) (residualOf g - residualOf f) := by
  have hd := (nat b L 3).neg.times he.lap (C := A) (by unfold expo at hL; push_cast; linarith)
  have hm := mean b hl
  have hh := hd.add (he.times ((hg.sub hm).add (hf.sub hm)) (by simp))
  refine hh.normalized.congr fun i => ?_
  filter_upwards [hf.nearby i,hg.nearby i] with z h₁ h₂
  let a := (b i).c.run z.2.1
  simp only [Probe.read,normalize,residualOf,Pi.sub_apply,residual,← sub_div]
  exact congrArg (· / z.1^2) (pde_diff (d := a.d) (f := f a (b i).D)
    (g := g a (b i).D) (h := z.1) h₁ h₂)

end Cost

end Corner.Lens
