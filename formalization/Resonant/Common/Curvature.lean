module
public import Resonant.Common.Chart

@[expose] public noncomputable section
namespace Corner.Common
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Crossing Away Isolate RankOne
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N} {D : Set (E N)} {U V : Family N}
  {v : Normal} {p u w : Field N} {i j k n M : ℕ} {a b c h r s t L A C θ K T β ε : ℝ}
  {ι κ : Type} {R : Regime ι} {H : ℕ → ℝ} {I : ℕ → ℕ} {σ : ι → ℝ} {flat : Bool}


open Mixed Corner.Germ
variable {Z : ι → Stage B}
open ScalarModel

def depth (Z : ι → Stage B) (R : Regime ι) (K : ℝ) (g : Param (X B) → ℝ) (i : ι) :=
  depthValue g (path Z R K i) (stretch Z R K i)

variable {g q : Param (X B) → ℝ}

namespace Estimates
variable (h₀ : Estimates R Z L A)
include h₀

lemma bending (ht : Tendsto (inputs Z R K) (narrow R).l (𝓝 0))
    (hg : ContDiffAt ℝ ω g 0) (hq : ContDiffAt ℝ ω q 0)
    (he : ∀ᶠ z in 𝓝 (0:Param (X B)), g (clear z) = z.2^2*q z) :
    Initial (narrow R) Prod.snd (fun i => depth Z R K g i.1) ∧
    Bends (narrow R) Prod.snd (fun i => depth Z R K g i.1) (fun i => eigen Z R i.1)
      (fun i t => q (path Z R K i.1 t)) := by
  have hp := h₀.param 2 K
  apply Mixed.bending (h₀.values 2) (hp.map hq ht) h₀.bounds.slope
    (principal_error hg he hp (h₀.params_path 2 K).noise (h₀.stretch_path 2 K) ht (h₀.recover K))
  exact (((h₀.stretch_path 2 K).pow 2).mul (hp.map hg ht)).reg

lemma initial (hg : Principal g) :
    ∀ᶠ K : ℝ in atTop, Initial (narrow R) Prod.snd (fun i => depth Z R K g i.1) := by
  obtain ⟨hg,q,hq,_,he⟩ := hg
  filter_upwards [tends_input h₀.fading] with K hk
  exact (h₀.bending (K := K) hk hg hq he).1

lemma bends (hg : Principal g) :
    Cost (Corner.Germ.powers (narrow R)) true (fun i =>
      iteratedDeriv 2 (depth Z R i.1 g i.2.1) i.2.2 +
        (deriv (eigen Z R i.2.1) 0)^2/2) := by
  obtain ⟨hg,q,hq,hq0,he⟩ := hg
  have hz := flat_map hq h₀.fading
  rw [hq0] at hz
  refine combine_curvature (base_cost (h₀.values 2).deriv.val)
    (base_cost h₀.speed_diff) hz (power_flat ?_)
  filter_upwards [tends_input h₀.fading] with K hk
  exact (h₀.bending (K := K) hk hg hq he).2

lemma curvature (hg : Principal g) (E : ℝ) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ i in (narrow R).l,
      |iteratedDeriv 2 (depth Z R K g i.1) i.2 + (deriv (eigen Z R i.1) 0)^2/2| ≤ R.h i.1^E :=
  powers_iff.mp (h₀.bends hg E)

lemma accuracy (E : ℝ) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ i in (narrow R).l, Accuracy (Z i.1).base (Z i.1).ref (Z i.1).j
      (R.h i.1) (R.h i.1^K) i.2 (R.h i.1^E) := by
  have hδ : ∀ᶠ i in (Corner.Germ.powers (narrow R)).l, 0 < epsilon (narrow R) i := by
    apply powers_iff.mpr
    exact Eventually.of_forall fun _ => (narrow R).pos.mono fun _ hi => Real.rpow_pos_of_pos hi _
  have ha := ScalarModel.root_accuracy (A := X B) (S := Corner.Germ.powers (narrow R))
    (p := fun i => inputs Z R i.1 i.2) (d := epsilon (narrow R)) (emb B) h₀.fading hδ
    (epsilon_flat _) (k := fun i => massAt Z R i.2.1 0 / cubic Z R i.2)
    (base_cost h₀.relative_mass) E
  filter_upwards [powers_iff.mp ha] with K hk
  filter_upwards [hk,h₀.span_pos K] with i hi hs
  exact ⟨hi.1,fun y hy => hi.2 _ (normalized_root (B := (Z i.1).base)
    (U := (Z i.1).ref) (i := (Z i.1).j) (H₀ := R.h i.1) (t := i.2)
    (δ := R.h i.1^K) hs hy)⟩

end Estimates

end Corner.Common
