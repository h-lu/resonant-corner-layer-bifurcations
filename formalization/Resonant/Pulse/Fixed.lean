module
public import Resonant.Pulse.Cube

@[expose] public noncomputable section
namespace Corner.Pulse
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y : E N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c h r s t C ε L A : ℝ} {H : ℕ → ℝ}
  {v : Normal} {U V : Family N} {f g u w χ η : Line} {q : Field N}
  {ι : Type} {l : Filter ι}


variable {F : Controls → Controls} {T : Code → Controls → Controls}

def Contracts (F : Controls → Controls) :=
  MapsTo F cubeSet cubeSet ∧ ∀ r s, Box r → Box s →
    ∀ i, ‖F r i - F s i‖ ≤ gap r s / 2

lemma fixed (hc : ContinuousOn F cubeSet) (h : Contracts F) :
    ∃ r, Box r ∧ F r = r ∧ ∀ s, Box s → F s = s → s = r := by
  have hl : LowerSemicontinuousOn (fun r => gap (F r) r) cubeSet := by
    apply lowerSemicontinuousOn_ciSup (f := fun i r => ‖F r i - r i‖)
      (fun r hr => gap_bdd (h.1 hr) hr)
    intro i
    exact (((continuous_apply i).comp_continuousOn hc).sub
      (continuous_apply i).continuousOn).norm.lowerSemicontinuousOn
  obtain ⟨r,hr,hm⟩ := hl.exists_isMinOn ⟨0,zero⟩ compact
  have hn : gap (F r) r ≤ gap (F r) r / 2 :=
    (hm (h.1 hr)).trans (ciSup_le (h.2 _ _ (h.1 hr) hr))
  have he := eq_of_gap (h.1 hr) hr (by linarith only [hn])
  refine ⟨r,hr,he,fun s hs hk => ?_⟩
  have hu : gap (F s) (F r) ≤ gap s r / 2 := ciSup_le (h.2 _ _ hs hr)
  rw [he,hk] at hu
  exact eq_of_gap hs hr (by linarith only [hu])

theorem solve (hc : ContinuousOn (Function.uncurry T) (univ ×ˢ cubeSet))
    (h : ∀ z, Contracts (T z)) :
    ∃ R : Code → Controls, Continuous R ∧
      ∀ z, Box (R z) ∧ T z (R z) = R z ∧ ∀ s, Box s → T z s = s → s = R z := by
  have hz (z) : ContinuousOn (T z) cubeSet :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun r hr => ⟨trivial,hr⟩)
  choose R hr using fun z => fixed (hz z) (h z)
  have : CompactSpace cubeSet := isCompact_iff_compactSpace.mp compact
  let R₀ : Code → cubeSet := fun z => ⟨R z,(hr z).1⟩
  have ht : Continuous R₀ := by
    apply continuous_iff_isClosed_graph.mpr
    have he : Function.graph R₀ = {x : Code × cubeSet | T x.1 x.2 = x.2.val} := by
      ext x
      change R₀ x.1 = x.2 ↔ T x.1 x.2.val = x.2.val
      refine ⟨fun h' => ?_,fun h' => Subtype.ext ((hr x.1).2.2 x.2 x.2.2 h').symm⟩
      rw [← h']
      exact (hr x.1).2.1
    rw [he]
    exact isClosed_eq (hc.comp_continuous (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)) fun x => ⟨trivial,x.2.2⟩)
      (continuous_subtype_val.comp continuous_snd)
  exact ⟨R,continuous_subtype_val.comp ht,hr⟩

end Corner.Pulse
