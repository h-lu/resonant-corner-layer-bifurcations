module
public import Resonant.Directional.Mass

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ : ℝ}


def pars (B : Base N) (R : Regime ι) (f : ι → RealPath N) (K : ℝ) (i : ι) (a : ℝ) :=
  parD B ((f i).data a) ((f i).ref a) ((f i).graph a) (R.h i) (R.h i^K)
def spans (B : Base N) (R : Regime ι) (f : ι → RealPath N) (K : ℝ) (i : ι) (a : ℝ) :=
  spanD B ((f i).graph a) (R.h i^K)

namespace Paths
variable (s : Paths B R L A₀ T p f)
include s

lemma core (K : ℝ) (n : ℕ) :
    Tame R p n (fun i a t => (pars B R f K i a t).1.1) := by
  have hd := tame_fixed p n (Cost.power R K)
  have hv := s.vector n
  have hT := (s.right n).smul hd
  have hl := (hv.clm (Z := X B →L[ℝ] ℝ) (pair B)).smul (hd.mul (s.inv_mass n))
  simp only [pars,parD,ScalarModel.scaled,ScalarModel.base,div_eq_mul_inv]
  exact (hd.prod (hd.mul (s.moment n))).prod ((hT.prod (hv.smul hd)).prod hl)

lemma noise (K : ℝ) (n : ℕ) :
    Tame R p n (fun i a t => (pars B R f K i a t).1.2) := by
  have hd := tame_fixed p n (inv_power R K)
  have he := s.error n
  have hp := ((s.right n).app he).smul (hd.pow 7).neg
  have hv := (s.vector n).bilin he (pair B)
  simp only [pars,parD,ScalarModel.scaled,ScalarModel.forcing,div_eq_mul_inv,mul_inv_rev,← inv_pow]
  exact hp.prod (hv.mul ((hd.pow 10).mul (s.inv_mass n)))

lemma params (K : ℝ) (n : ℕ) : Tame R p n (pars B R f K) := by
  have hl : Tame R p n (fun i a t => (pars B R f K i a t).2) := by
    simp only [pars,parD,ScalarModel.scaled,div_eq_mul_inv]
    exact (s.eigen n).mul (s.inv_span K n)
  exact ((s.core K n).prod (s.noise K n)).prod hl

lemma regular (K : ℝ) :
    ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ), ∀ t ∈ times R p i,
      ContDiffAt ℝ ∞ (pars B R f K i a) t ∧ ContDiffAt ℝ ∞ (spans B R f K i a) t := by
  filter_upwards [(s.params K 0).reg,(s.span K 0).reg] with i hi hj
  filter_upwards [hi,hj] with a ha hb t ht
  exact ⟨ha _ ht,hb _ ht⟩

end Paths
end Corner.Directional
