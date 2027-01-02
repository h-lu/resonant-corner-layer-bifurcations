module
public import Resonant.CutFlow.Stable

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

structure Slice (v : Normal) (M : Fin r → Cylinder) (S : Fin r → Levels)
    (β : Weight B) (U : Family N) (h : ℝ) : Prop where
  list : ListAt v M S h
  base : At B U h
  cuts : ∃ t, h^10 < t ∧ ModeRank.Cut M S h (-t) ∧ ModeRank.Cut M S h t
  match_count : ∀ a b, ModeRank.Cut M S h a → ModeRank.Cut M S h b → a ≤ b →
    WCount B.d U β.field (density N) h (Icc a b) (amount M S h (Icc a b))

lemma slices (H : TubeChart.Assembly v B.d D U P M β.field)
    (G : BandRank.Models v M S F) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Slice v M S β U h := by
  obtain ⟨c,hc,he⟩ := ExtractWave.transfer H
  obtain ⟨e,C,ht,_⟩ := he 12 (by norm_num) (4*r)
  obtain ⟨d,hd,hi⟩ := Crossing.interval B H.reference.1
  have hl : Tendsto (fun h : ℝ => h^8) (𝓝[>] 0) (𝓝 0) := by
    simpa using Azimuth.small.pow 8
  filter_upwards [ModeRank.cuts G,ht,Ioo_mem_nhdsGT hd,hl.eventually (gt_mem_nhds hc)]
    with h hh ht' hp hsmall
  refine ⟨hh.1,hi h hp,hh.2,?_⟩
  intro a b ha hb hab
  obtain ⟨hw,hr⟩ := hh.1.band ha hb hab
  exact (ht' a b _ ⟨(abs_lt.mp (ha.inside.trans hsmall)).1,
    (abs_lt.mp (hb.inside.trans hsmall)).2,hr,hw⟩).2.1.1

def diff (β : Weight B) (U : Family N) (M : Fin r → Cylinder) (S : Fin r → Levels)
    (h a : ℝ) : ℤ := (count β U h a : ℤ) - amount M S h (Iio a)

lemma Slice.clear (H : Slice v M S β U h) (ha : ModeRank.Cut M S h a) : Clear β U h a := by
  have he := H.match_count a a ha ha le_rfl
  rw [ha.empty] at he
  exact he

lemma Slice.const_of_le (H : Slice v M S β U h) (ha : ModeRank.Cut M S h a) (hb : ModeRank.Cut M S h b)
    (hab : a ≤ b) : diff β U M S h a = diff β U M S h b := by
  obtain ⟨A⟩ := Cluster.spectrum β H.base.pos H.base.field
  have hu := (H.clear hb).add A hab (H.match_count a b ha hb hab)
  have hv := hb.add H.list hab
  unfold diff
  omega

lemma Slice.const (H : Slice v M S β U h) (ha : ModeRank.Cut M S h a) (hb : ModeRank.Cut M S h b) :
    diff β U M S h a = diff β U M S h b := by
  rcases le_total a b with he|he
  · exact H.const_of_le ha hb he
  exact (H.const_of_le hb ha he).symm

end Corner.CutFlow
