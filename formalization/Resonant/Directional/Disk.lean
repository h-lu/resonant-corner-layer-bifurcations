module
public import Resonant.Directional.Vary
public import Resonant.Germ.ComplexJets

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


def cylinder (R : Regime ι) (p β : ℝ) :=
  fun i => times R p i ×ˢ closedBall (0:ℂ) (R.h i ^ β / 2)
lemma cylinder_compact (R : Regime ι) (p β : ℝ) : ∀ᶠ i in R.l, IsCompact (cylinder R p β i) :=
  Eventually.of_forall fun _ => isCompact_Icc.prod (isCompact_closedBall _ _)

lemma cylinder_fst (R : Regime ι) (p β : ℝ) :
    ∀ᶠ i in R.l, MapsTo Prod.fst (cylinder R p β i) (times R p i) :=
  Eventually.of_forall fun _ _ h => h.1

lemma disk_pull {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {v : ι → ℝ → ℝ → Y} (h : Tame R p n v) (β : ℝ) :
    Jets R (cylinder R p β) Prod.fst n (fun i a _ => v i a) :=
  h.pull (cylinder_compact R p β) continuous_fst (cylinder_fst R p β)

lemma disk_var (R : Regime ι) (p β : ℝ) (n : ℕ) :
    Jets R (cylinder R p β) Prod.fst n (fun _ _ z _ => z.2) := by
  refine Jets.fixed (v := fun _ _ (z : ℝ × ℂ) => z.2) ?_ Prod.fst n
  refine One.static (cylinder_compact R p β) (Eventually.of_forall fun _ => continuous_snd.continuousOn)
    (v := fun _ z => z.2) (Cost.of_le (Rate.power _ β) ?_)
  apply over_iff.mpr
  filter_upwards [R.pos] with i hp z hz
  have h : ‖z.2‖ ≤ R.h i ^ β / 2 := by simpa using hz.2
  exact h.trans (half_le_self (Real.rpow_nonneg hp.le _))

lemma small_complex {s : ℝ} {z : ℂ} (hh : 0 < h) (hm : h^A₀ / 2 ≤ s)
    (hz : ‖z‖ ≤ h ^ β / 2) :
    ‖(↑((s * (h^K)^5)⁻¹) : ℂ)*z‖ ≤ h^(β-(A₀+5*K)) := by
  have hs : 0 < s := (half_pos (Real.rpow_pos_of_pos hh _)).trans_le hm
  have hw : 0 < s * (h^K)^5 := mul_pos hs (pow_pos (Real.rpow_pos_of_pos hh K) _)
  have he : h^(A₀+5*K) = h^A₀ * (h^K)^5 := by
    rw [Real.rpow_add hh,mul_comm 5 K,← Real.rpow_mul_natCast hh.le K 5]
    norm_num
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hw).le,inv_mul_le_iff₀ hw]
  refine hz.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (by positivity)) (by positivity)))
  rw [Real.rpow_sub hh,he]
  field_simp

def argC (B : Base N) (R : Regime ι) (f : ι → RealPath N) (K : ℝ)
    (i : ι) (a : ℝ) (z : ℝ × ℂ) (t : ℝ) :=
  (pars B R f K i a t,(↑((spans B R f K i a t)⁻¹):ℂ)*z.2)

lemma Paths.disk_jets (s : Paths B R L A₀ T p f) (K β : ℝ) (n : ℕ) :
    Jets R (cylinder R p β) Prod.fst n (argC B R f K) := by
  have hu := (disk_pull (s.inv_span K n) β).clm Complex.ofRealCLM
  exact (disk_pull (s.params K n) β).prod (hu.mul (disk_var R p β n))

lemma Room.disk_origin (s : Room B R L A₀ K T p β f) :
    Tendsto (start (obs Prod.fst (argC B R f K))) (across R (cylinder R p β)).l (𝓝 0) := by
  have h := pull_across (cylinder_fst R p β)
  refine (s.origin.comp h).prodMk_nhds ?_
  refine squeeze_zero_norm' ?_ ((R.rpow (sub_pos.mpr s.disk)).comp (range_fst R (cylinder R p β)))
  apply over_iff.mpr
  filter_upwards [R.pos,over_iff.mp s.lower] with i hp hi z hz
  exact small_complex (K := K) hp (hi _ hz.1) (z := z.2) (by simpa using hz.2)
end Corner.Directional
