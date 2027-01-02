module
public import Resonant.Common.Orient
public import Resonant.Locality.Anchor
public import Resonant.Isolate.Physical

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


def replace (B : Base N) {p : Field N} (hp : Smooth B.d.closed p) : Base N :=
  ⟨B.d.mean p,Means.mean_geometry B.ok hp⟩

/-- Each choice of mean retains its own reference and its own eventual starting index. -/
structure Series (B : Base N) (v : Normal) (D : Set (E N)) (H : ℕ → ℝ) (L A : ℝ) where
  p : Field N
  smooth : Smooth B.d.closed p
  U : Family N
  ref : Reference v (B.d.mean p) D U
  J : ℕ → ℕ
  start : SeqFlat H (fun i => level (replace B smooth) U (J i) (H i))
  init : ∀ᶠ i in atTop, ∃ w, Center (replace B smooth) U (H i) (J i) L A w

abbrev Batch (B : Base N) (v : Normal) (D : Set (E N)) (H : ℕ → ℝ) (L A : ℝ) :=
  Series B v D H L A × ℕ

def stage (i : Batch B v D H L A) : Stage B :=
  ⟨i.1.p,i.1.smooth,i.1.U,i.1.J i.2⟩

namespace Series
variable (F : Series B v D H L A)
abbrev base := replace B F.smooth

lemma exists_of_isolated (B : Base N) (hp : Smooth B.d.closed p)
    (hu : Reference v (B.d.mean p) D U) (hi : Isolated (B.d.mean p) U H L A 1) :
    ∃ F : Series B v D H L A, F.p = p ∧ F.U = U := by
  obtain ⟨ε,he,hg⟩ := Crossing.interval (replace B hp) (U := U) hu.1
  obtain ⟨J,Y,hj,hy⟩ := Isolate.seed hg he hi
  exact ⟨⟨p,hp,U,hu,J,hj,hy.mono fun _ h => ⟨_,h⟩⟩,rfl,rfl⟩

lemma down_one (hh : Down H) {P : ℝ → Prop} (he : ∀ᶠ h in 𝓝[>] (0:ℝ), P h) :
    ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ H i → P (timeH (H i) t) := by
  have h := boxes_iff.mp ((time_down (boxes_small (centers hh) one_pos)).eventually he)
  simp only [Real.rpow_one] at h
  exact h

lemma absorb (hh : Down H) (C : ℝ) : ∀ᶠ i in atTop, C ≤ H i ^ (-1:ℝ) := by
  have ht : Tendsto (fun i => C*H i) atTop (𝓝 0) := by simpa using hh.2.2.const_mul C
  filter_upwards [ht.eventually (Iic_mem_nhds zero_lt_one)] with i hi
  rw [Real.rpow_neg (hh.1 i).le,Real.rpow_one,← one_div,le_div_iff₀ (hh.1 i)]
  exact hi

lemma ref_bound (hv : Calibrated v) (hD : Label B.d D) (hh : Down H) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ H i →
      ‖iteratedDeriv n (fun s => LogBounds.ref F.base F.U (timeH (H i) s)) t‖ ≤ H i ^ (-1:ℝ) := by
  obtain ⟨ε,he,hg⟩ := Crossing.interval F.base F.ref.1
  obtain ⟨C,hc,ha⟩ := LogBounds.reference F.base.ok hv hD F.ref n
  filter_upwards [down_one hh (Ioo_mem_nhdsGT he),down_one hh ha,absorb hh C]
    with i hi hj ha t ht
  refine le_trans ?_ ha
  rw [ContinuousMap.norm_le _ hc.le]
  intro x
  rw [Real.norm_eq_abs,← LogBounds.log_real (h := H i) (t := t)
    (LogBounds.ref_repr hg (hi t ht)) n x]
  exact hj t ht _ x.2

end Series

def each (κ : Type) (l : Filter ι) : Filter (κ × ι) where
  sets := {s | ∀ x : κ, ∀ᶠ i in l, (x,i) ∈ s}
  univ_sets := fun _ => univ_mem
  sets_of_superset := fun h hs x => (h x).mono fun _ hi => hs hi
  inter_sets := fun h k x => (h x).and (k x)

lemma each_iff {l : Filter ι} {P : κ × ι → Prop} :
    (∀ᶠ i in each κ l, P i) ↔ ∀ x : κ, ∀ᶠ j in l, P (x,j) := Iff.rfl

def batch (B : Base N) (v : Normal) (D : Set (E N)) (hh : Down H) (L A : ℝ) :
    Regime (Batch B v D H L A) :=
  ⟨each _ atTop,fun i => H i.2,fun _ h _ => (down hh) h⟩


lemma estimates (B : Base N) (hv : Calibrated v) (hD : Label B.d D)
    (hh : Down H) (L A : ℝ) : Estimates (batch B v D hh L A) stage L A := by
  constructor
  · apply each_iff.mpr
    intro F
    obtain ⟨ε,he,hg⟩ := interval F.base F.ref.1
    exact (Series.down_one hh (Ioo_mem_nhdsGT he)).mono fun _ hi => ⟨ε,hg,hi⟩
  · refine Cost.of_le (Rate.power _ (-1)) (each_iff.mpr fun F => ?_)
    exact Series.absorb hh ‖Folds.mean F.base‖
  · intro j
    apply Cost.of_le (Rate.power _ (-1))
    apply boxes_iff.mpr
    apply each_iff.mpr
    intro F
    filter_upwards [F.ref_bound hv hD hh j] with i hi t ht
    rw [Real.rpow_one] at ht
    exact hi t ht
  · intro j K
    apply boxes_iff.mpr
    apply each_iff.mpr
    intro F
    have hg := LogBounds.residual_jets (B := F.base) F.ref.1 F.ref.2.1
      (boxes_small (centers hh) one_pos) j 0
    exact boxes_iff.mp (hg.value K)
  · exact each_iff.mpr fun F => F.init
  intro K
  exact each_iff.mpr fun F => Locality.flat_centers hh F.start K

theorem common_frame (B : Base N) (hv : Calibrated v) (hD : Label B.d D)
    (hh : Down H) (L A : ℝ) :
    ∀ᶠ s : ℝ in atTop, ∀ F : Series B v D H L A, ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ H i ^ s →
      Frame F.base F.U (timeH (H i) t) (F.J i) (H i^L) (H i^A) := by
  let R := batch B v D hh L A
  have ht := (estimates B hv hD hh L A).frame (R' := narrow R) (π := Prod.fst) (shrink_fst R) (fun _ => rfl) (narrow_var R)
  exact (narrow_iff.mp ht).mono fun _ hi => each_iff.mp (boxes_iff.mp hi)

end Corner.Common
