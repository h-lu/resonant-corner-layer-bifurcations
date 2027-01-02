module
public import Resonant.CutFlow.Offset
public import Resonant.FlatChoice.Select
public import Resonant.Physical.Ordered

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

lemma plain (A : Cluster.Spectrum β U h) :
    Count B.d h (U h) (Iio 0) (count β U h 0) := by
  obtain ⟨D⟩ := Physical.expansion A.setup.plain
  obtain ⟨g,hg,hw⟩ := D.realize
  obtain ⟨n,z,hi,hn,_⟩ := A.data.inertia D A.mode (A.data.ortho_fields A.rep) hg (D.ortho_fields hw)
  rw [counted_at A, (A.count (c := 1) bddAbove_Iio one_pos).unique hn]
  exact hi.1

lemma size (A : Cluster.Spectrum β U h) (Z : Cluster.Spectrum β Y h)
    (he : SupLE B.d (Y h - U h) (h^12)) :
    ‖perturb β h A.base h Z.base‖ ≤ 2*‖β.square‖*h^11 := by
  have hh := A.setup.pos
  have hb : ‖Z.base - A.base‖ ≤ h^12 := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    rw [ContinuousMap.sub_apply,← Z.base_eq,← A.base_eq,Real.norm_eq_abs]
    exact he x x.2
  have hx : perturb β h A.base h Z.base = (2/h) • (β.square * (Z.base - A.base)) := by
    ext x
    simp only [perturb,pot,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
      ContinuousMap.sub_apply,smul_eq_mul]
    field_simp
    ring
  rw [hx,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2/h)]
  apply (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity : 0 ≤ 2/h)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (norm_nonneg β.square))
    (by positivity : 0 ≤ 2/h)).trans_eq
  field_simp

lemma trap (A : Cluster.Spectrum β U h) (Z : Cluster.Spectrum β Y h)
    (he : SupLE B.d (Y h - U h) (h^12)) (hs : 2*‖β.square‖*h < 1) (ht : h^10 < t) :
    count β U h (-t) ≤ count β Y h 0 ∧ count β Y h 0 ≤ count β U h t := by
  have hh := A.setup.pos
  have hq : ‖perturb β h A.base h Z.base‖ < t := by
    apply (size A Z he).trans_lt
    apply lt_trans _ ht
    convert mul_lt_mul_of_pos_right hs (pow_pos hh 10) using 1 <;> ring
  have E := transport β hh hh A.base Z.base
  rw [show ratio h h = 1 from mul_inv_cancel₀ (pow_ne_zero 2 hh.ne')] at E
  obtain ⟨L⟩ := sublevel A (-t)
  obtain ⟨R⟩ := sublevel A t
  obtain ⟨G⟩ := sublevel Z 0
  constructor
  · exact compare_families (a := -t) (b := 0) E one_pos
      (fun _ hi => le_of_lt hi) (fun _ hi => not_lt.mp hi) (by linarith) L G
  exact compare_families (a := 0) (b := t) (OffCount.reverse E one_pos) (by norm_num)
    (fun _ hi => le_of_lt hi) (fun _ hi => not_lt.mp hi) (by simpa using hq) G R

lemma monotone (H : ListAt v M S h) (hab : a ≤ b) :
    amount M S h (Iio a) ≤ amount M S h (Iio b) := by
  apply Finset.sum_le_sum
  intro l _
  exact ncard_le_ncard (fun _ hx => ⟨hx.1,lt_of_lt_of_le hx.2 hab⟩)
    ((H.listed l).finite bddAbove_Iio)

end Corner.CutFlow
