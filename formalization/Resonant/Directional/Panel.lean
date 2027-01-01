module
public import Resonant.Directional.Parameters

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


def panel (R : Regime ι) (p T : ℝ) := fun i => times R p i ×ˢ times R T i
lemma panel_compact (R : Regime ι) (p T : ℝ) : ∀ᶠ i in R.l, IsCompact (panel R p T i) :=
  Eventually.of_forall fun _ => isCompact_Icc.prod isCompact_Icc

lemma One.extend {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {v : ι → ℝ → ℝ → Y} (h : One R (times R p) v) (T : ℝ) :
    One R (panel R p T) (fun i a z => v i a z.1) :=
  h.pull (panel_compact R p T) continuous_fst (Eventually.of_forall fun _ _ hx => hx.1)

lemma panel_x (R : Regime ι) (p T : ℝ) :
    One R (panel R p T) (fun _ _ z => z.2) := by
  refine One.static (panel_compact R p T) (Eventually.of_forall fun _ => continuous_snd.continuousOn)
    (v := fun _ z => z.2) (Cost.of_le (Rate.power _ T) ?_)
  exact over_iff.mpr (Eventually.of_forall fun _ _ hz => abs_le.mpr hz.2)

lemma sup_cont {J : Type} [TopologicalSpace J] {S : Set J} {F : J × E N → ℝ} {g : J → X B}
    (hc : ContinuousOn F (S ×ˢ B.d.closed))
    (he : ∀ x ∈ S, ∀ y : B.d.closed, F (x,y) = g x y) : ContinuousOn g S := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply ContinuousMap.continuous_of_continuous_uncurry
  let m := fun z : (↥S) × (↥B.d.closed) => (z.1.val,z.2.val)
  have hm : Continuous m := by unfold m; fun_prop
  have hF : Continuous (F ∘ m) := hc.comp_continuous hm (fun z => ⟨z.1.2,z.2.2⟩)
  exact hF.congr (fun z => he _ z.1.2 z.2)

def corr (B : Base N) (f : ι → RealPath N) (i : ι) (a : ℝ) (z : ℝ × ℝ) :=
  restrict B ((f i).graph a |>.z z.1 z.2)
def waves (B : Base N) (f : ι → RealPath N) (i : ι) (a : ℝ) (z : ℝ × ℝ) :=
  waveD B ((f i).graph a) z.1 z.2

namespace Paths
variable (s : Paths B R L A₀ T p f)
include s

lemma correction : One R (panel R p T) (corr B f) := by
  let G := fun i a (z : (ℝ × ℝ) × E N) => ((f i).graph a).z z.1.1 z.1.2 z.2
  have he : ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ), ∀ z ∈ panel R p T i,
      ∀ y : B.d.closed, G i a (z,y) = corr B f i a z y := by
    filter_upwards [s.slices] with i hi
    filter_upwards [hi] with a ha z hz
    have h := ha _ hz.1
    exact restrict_real (φ := ((f i).graph a).z z.1 z.2) (fun y hy =>
      (((h.graph (abs_le.mpr hz.2)).1.1 _ (h.closed.symm ▸ hy))).continuousAt.continuousWithinAt)
  have hg : One R (fun i => panel R p T i ×ˢ B.d.closed) G := by
    refine from_zero ((panel_compact R p T).mono fun _ hi => hi.prod B.ok.compact) ?_ ?_
    · filter_upwards [s.slices] with i hi z hz
      exact (hi.self_of_nhds _ hz.1.1).correction_reg (abs_le.mpr hz.1.2) hz.2
    · obtain ⟨C,hc,hk⟩ := s.bounds 0
      exact ⟨C,hc,hk.mono fun _ hi => hi.2.2.2.2.1⟩
  exact hg.sup (panel_compact R p T) ((hg.cont.and he).mono fun _ hi =>
    sup_cont hi.1 hi.2.self_of_nhds) he

lemma wave : One R (panel R p T) (waves B f) := by
  have hv := (s.vector 0).base.extend T
  have hx := (panel_x R p T).clm (Z := Operator B) (ContinuousLinearMap.lsmul ℝ ℝ)
  apply ((hx.app hv).add s.correction).congr
  filter_upwards [s.slices] with i hi
  filter_upwards [hi] with a ha
  intro z hz
  have h := ha _ hz.1
  have ht : |z.2| ≤ R.h i ^ T := abs_le.mpr hz.2
  have hc : Realizes B (((f i).graph a).z z.1 z.2) (corr B f i a z) :=
    restrict_real (fun _ hy => ((h.graph ht).1.1 _ (h.closed.symm ▸ hy)).continuousAt.continuousWithinAt)
  exact ContinuousMap.ext fun y =>
    ((h.wave_real ht) y).symm.trans (((h.vec_real.smul z.2).add hc) y)

end Paths
end Corner.Directional
