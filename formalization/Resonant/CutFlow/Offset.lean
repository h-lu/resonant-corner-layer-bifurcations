module
public import Resonant.CutFlow.Slices

@[expose] public noncomputable section
namespace Corner.CutFlow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster Away Crossing
open ModeRank (ListAt amount)
open BandTransfer (density_pos)
variable {N k n m r : ℕ} {B : Base N} {β : Weight B} {U Y : Family N}
  {v : Normal} {D : Set (E N)} {P : Feet N r} {M : Fin r → Cylinder}
  {S : Fin r → Levels} {F : Fin r → Traveling}
  {a b c h t K L ρ ε δ : ℝ} {I J : Set ℝ} {q : X B}
  {A : Cluster.Spectrum β U h} {A' : Cluster.Spectrum β Y t}

lemma offset (H : TubeChart.Assembly v B.d D U P M β.field)
    (G : BandRank.Models v M S F) :
    ∃ z : ℤ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ a, ModeRank.Cut M S h a →
      diff β U M S h a = z := by
  obtain ⟨ε,hε,hh⟩ := (nhdsGT_basis 0).mem_iff.mp (slices H G)
  have hs : ∀ h ∈ Ioo 0 ε, Slice v M S β U h := fun _ hi => hh hi
  have hi : Interval B U ε := fun h he => (hs h he).base
  choose! τ hτ using (fun h he => (hs h he).cuts)
  let f (h : ℝ) := diff β U M S h (τ h)
  have hc : ContinuousOn f (Ioo 0 ε) := by
    intro h he
    have ha := (hτ h he).2.2
    have hg := (hs h he).clear ha
    have hd : f =ᶠ[𝓝 h] fun _ => f h := by
      filter_upwards [hg.stable hi he,ha.near (hs h he).list,isOpen_Ioo.eventually_mem he]
        with t ht hn ho
      obtain ⟨hc,hm⟩ := hn (hs t ho).list
      dsimp only [f]
      rw [(hs t ho).const (hτ t ho).2.2 hc,diff,diff,ht,hm]
    exact (continuousAt_const.congr hd.symm).continuousWithinAt
  obtain ⟨x,hx⟩ := exists_between hε
  refine ⟨f x,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with h he
  intro a ha
  exact ((hs h he).const ha (hτ h he).2.2).trans (isPreconnected_Ioo.constant hc he hx)

end Corner.CutFlow
