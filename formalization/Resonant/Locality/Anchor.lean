module
public import Resonant.Locality.Cube
public import Resonant.Isolate.Seed
public import Resonant.Away.Branch

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


open Crossing Isolate RankOne
variable {H : ℕ → ℝ} {I : ℕ → ℕ} {L A : ℝ} {Y₀ W₀ : ℕ → Field N} {α₀ β₀ : ℕ → ℝ}

lemma flat_centers (hh : Down H) (hf : SeqFlat H α₀) :
    Cost (centers hh) true α₀ := by
  intro k
  obtain ⟨p,hp⟩ := (short_iff.mp (at_center hh hf k)).exists
  exact hp.mono fun i hi => hi 0 (by simpa using Real.rpow_nonneg (hh.1 i).le p)

lemma seq_centers (hh : Down H) (hf : Cost (centers hh) true α₀) : SeqFlat H α₀ := by
  intro k _
  exact ⟨1,one_pos,(hf k).mono fun i hi => by rwa [one_mul,← Real.norm_eq_abs]⟩

lemma regular_at (B : Base N) (hs : SmoothN B.d U) (hh : Down H) :
    ∀ᶠ i in atTop, At B U (H i) := by
  obtain ⟨ε,he,hs⟩ := interval B hs
  exact ((down hh).eventually (Ioo_mem_nhdsGT he)).mono fun _ hi => hs _ hi

structure Anchor (B : Base N) (U : Family N) (h L A : ℝ) (j : ℕ) (b : ℝ) (φ : Field N) : Prop where
  reg : At B U h
  value : level B U j h = b
  mode : Mode B.d h (U h) b φ
  center : |b| < h ^ L / 8
  gap : ∀ i, i ≠ j → 2 * h ^ L ≤ |level B U i h|
  lower : 2 * h ^ A ≤ cube B.d φ

lemma Anchor.margin (ha : Anchor B U h L A j b φ) : Margin B U h j (2*h^L) := by
  have hp := Real.rpow_pos_of_pos ha.reg.pos L
  exact ⟨ha.reg,by positivity,by rw [ha.value]; linarith [ha.center],fun i hi => by
    linarith [ha.gap i hi]⟩

lemma Anchor.separated (ha : Anchor B U h L A j b φ) : SeparatedAt B.d h (U h) b L := by
  refine ⟨ha.value ▸ ha.margin.count,fun c hc hn => ?_⟩
  obtain ⟨i,rfl⟩ := ha.reg.occurs hc
  have he := ha.gap i fun h => hn (h ▸ ha.value)
  linarith only [he,ha.center,abs_nonneg b,abs_sub_abs_le_abs_sub (level B U i h) b,
    abs_sub_comm b (level B U i h)]

lemma Anchor.count (ha : Anchor B U h L A j b φ) :
    Count B.d h (U h) (Iio (-(h^L))) j := by
  simpa only [mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using ha.margin.below

theorem anchors (B : Base N) (hs : SmoothN B.d U) (hi : Isolated B.d U H L A 2) :
    ∃ (I : ℕ → ℕ) (α₀ : ℕ → ℝ) (Y₀ : ℕ → Field N), SeqFlat H α₀ ∧ ∀ᶠ i in atTop, Anchor B U (H i) L A (I i) (α₀ i) (Y₀ i) := by
  obtain ⟨hh,_,_,b,hb,hg⟩ := hi
  obtain ⟨Y,hY⟩ := select_eventually hg
  obtain ⟨I,hI⟩ := select_eventually (P := fun i j => Anchor B U (H i) L A j (b i) (Y i))
    (show ∀ᶠ i in atTop, ∃ j, Anchor B U (H i) L A j (b i) (Y i) from by
      filter_upwards [hY,regular_at B hs hh,small (flat_centers hh hb) L
        (show (0:ℝ) < 1/8 by norm_num)] with i hi hr hc
      obtain ⟨j,hj⟩ := one_index hr.spectrum hi.2.1
      have he : level B U j (H i) = b i := (hr.level j).trans ((hj j).mpr rfl)
      refine ⟨j,hr,he,hi.1,?_,fun k hk => hi.2.2.1 _ (hr.ordered k).1 ?_,hi.2.2.2⟩
      · rw [Real.norm_eq_abs] at hc
        exact hc.trans_le (by change 1 / 8 * H i ^ L ≤ H i ^ L / 8; ring_nf; exact le_rfl)
      rw [hr.level]
      exact mt (hj k).mp hk)
  exact ⟨I,b,Y,hb,hI⟩

end Corner.Locality
