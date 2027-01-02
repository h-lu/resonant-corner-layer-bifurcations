module
public import Resonant.Directional.Panel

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


def argsD (B : Base N) (R : Regime ι) (f : ι → RealPath N) (K : ℝ)
    (i : ι) (a : ℝ) (z : ℝ × ℝ) : ScalarModel.Arg (X B) :=
  (pars B R f K i a z.1,z.2 / (R.h i ^ K)^5)

lemma normed (R : Regime ι) (p : ℝ) (ht : 5*K < T) :
    Tendsto (fun z : ι × ℝ × ℝ => z.2.2 / (R.h z.1 ^ K)^5) (across R (panel R p T)).l (𝓝 0) := by
  refine squeeze_zero_norm' ?_ ((R.rpow (sub_pos.mpr ht)).comp (range_fst R (panel R p T)))
  apply over_iff.mpr
  filter_upwards [R.pos] with i hi z hz
  change ‖z.2 / (R.h i ^ K)^5‖ ≤ R.h i ^ (T-5*K)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos (Real.rpow_pos_of_pos hi K) 5),
    Real.rpow_sub hi,mul_comm 5 K,← Real.rpow_mul_natCast hi.le K 5]
  norm_num
  exact div_le_div_of_nonneg_right (abs_le.mpr hz.2) (by positivity)

lemma Paths.args (s : Paths B R L A₀ T p f) (K : ℝ) :
    One R (panel R p T) (argsD B R f K) := by
  have h := (s.params K 0).base.extend T
  refine h.prod (One.static (panel_compact R p T) ?_ (v := fun i z => z.2 / (R.h i ^ K)^5) ?_)
  · exact Eventually.of_forall fun _ => (continuous_snd.div_const _).continuousOn
  · exact Corner.Germ.cost_div (panel_x R p T).val
      (Corner.Germ.poly_inv_pow (inv_power (across R (panel R p T)) K) 5)

structure Room (B : Base N) (R : Regime ι) (L A₀ K T p β : ℝ) (f : ι → RealPath N) : Prop
    extends Paths B R L A₀ T p f where
  width : 5*K < T
  disk : A₀ + 5*K < β
  origin : Tendsto (start (pars B R f K)) (during R p).l (𝓝 0)
  interior : ∀ᶠ i in R.l, ∀ t ∈ times R p i,
    ScalarModel.Interior (pars B R f K i 0 t) ((R.h i ^ K)^5) (spans B R f K i 0 t)
      (R.h i ^ T) (R.h i ^ L) (R.h i ^ β)
  center : ∀ᶠ i in R.l, ∀ t ∈ times R p i,
    |(ScalarModel.form (X B)).center (pars B R f K i 0 t) ((R.h i^K)^5)| < R.h i ^ T
  fixed : ∀ᶠ i in R.l, ∀ z ∈ panel R p T i,
    matchWave B ((f i).data 0) ((f i).ref 0) ((f i).graph 0) (R.h i) (R.h i^K) z.1 z.2 ∧
    ‖waves B f i 0 z‖ < R.h i ^ L / 8

namespace Room
variable (s : Room B R L A₀ K T p β f)
include s

lemma args_small :
    Tendsto (start (argsD B R f K)) (across R (panel R p T)).l (𝓝 0) := by
  have hp : ∀ᶠ i in R.l, MapsTo Prod.fst (panel R p T i) (times R p i) :=
    Eventually.of_forall fun _ _ hz => hz.1
  exact (s.origin.comp (pull_across hp)).prodMk_nhds (normed R p s.width)

lemma tests {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ), ∀ z ∈ panel R p T i,
      LocalTest (B := B) c (argsD B R f K i a z) :=
  (s.args K).stable (P := fun _ => LocalTest (B := B) c)
    (s.args_small.eventually (eventually_eventually_nhds.mpr (local_test B hc)))

end Room
end Corner.Directional
