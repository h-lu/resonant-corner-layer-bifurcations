module
public import Resonant.Directional.Disk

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


def chart (B : Base N) (R : Regime ι) (f : ι → RealPath N) (K : ℝ) (i : ι) (a : ℝ) :=
  completeChart B ((f i).data a) ((f i).ref a) ((f i).graph a) (R.h i) (R.h i^K)
def level (B : Base N) (R : Regime ι) (f : ι → RealPath N) (K : ℝ) (i : ι) (a : ℝ) :=
  completeLevel B ((f i).data a) ((f i).ref a) ((f i).graph a) (R.h i) (R.h i^K)

namespace Room
variable (s : Room B R L A₀ K T p β f)
include s

lemma scale (k : ℕ) :
    One R (times R p) (fun i a => iteratedDeriv k (chart B R f K i a).s) :=
  ((s.params K k).map ScalarModel.scale_reg s.origin).each k le_rfl

lemma unit {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in R.l, ∀ t ∈ times R p i, |(chart B R f K i 0).s t - 1| ≤ ε := by
  have ht := (ScalarModel.scale_reg (A := X B)).continuousAt.tendsto.comp s.origin
  rw [ScalarModel.scale_one] at ht
  exact over_iff.mp ((Metric.tendsto_nhds.mp ht ε he).mono fun _ hi =>
    (Real.dist_eq _ _).symm.le.trans hi.le)

lemma level_jets (k l : ℕ) : Jets R (cylinder R p β) Prod.fst k
    (fun i a z t => iteratedDeriv l (level B R f K i a t) z.2) := by
  have hg := (s.disk_jets K β k).map ((ScalarModel.series (X B)).regular_coeff l) s.disk_origin
  have hv := (disk_pull (s.span K k) β).clm Complex.ofRealCLM
  have hi := (disk_pull (s.inv_span K k) β).clm Complex.ofRealCLM
  apply (hv.mul ((hi.pow l).mul hg)).congr
  exact Eventually.of_forall fun i => Eventually.of_forall fun a z _ =>
    Eventually.of_forall fun t =>
      (ScalarModel.series (X B)).extended_deriv l (pars B R f K i a t) (spans B R f K i a t) z.2

lemma hol (k l : ℕ) :
    One R (cylinder R p β) (fun i a z =>
      iteratedDeriv k (fun t => iteratedDeriv l (level B R f K i a t) z.2) z.1) :=
  (s.level_jets k l).each _ le_rfl

end Room
end Corner.Directional
