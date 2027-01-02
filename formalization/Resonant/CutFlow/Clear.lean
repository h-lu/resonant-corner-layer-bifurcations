module
public import Resonant.CutFlow.Compare

@[expose] public noncomputable section
namespace Corner.CutFlow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster Away Crossing
open ModeRank (Cut ListAt amount)
open BandTransfer (density_pos)
variable {N k n m r : ℕ} {B : Base N} {β : Weight B} {U Y : Family N}
  {v : Normal} {D : Set (E N)} {P : Feet N r} {M : Fin r → Cylinder}
  {S : Fin r → Levels} {F : Fin r → Traveling}
  {a b c h t K L ρ ε δ : ℝ} {I J : Set ℝ} {q : X B}
  {A : Cluster.Spectrum β U h} {A' : Cluster.Spectrum β Y t}

def Clear (β : Weight B) (U : Family N) (h a : ℝ) :=
  WCount B.d U β.field (density N) h (Icc a a) 0

lemma Clear.ne (H : Clear β U h a) (A : Cluster.Spectrum β U h) (i : ℕ) :
    A.val i ≠ a := by
  have he := (A.count (c := density N) (I := Icc a a) bddAbove_Icc
    (density_pos _ A.setup.pos)).unique H
  rw [ncard_eq_zero (A.finite bddAbove_Icc)] at he
  intro hi
  have hh : i ∈ A.val ⁻¹' Icc a a := ⟨hi.ge,hi.le⟩
  rw [he] at hh
  exact hh

lemma Clear.add (H : Clear β U h b) (A : Cluster.Spectrum β U h) (hab : a ≤ b)
    (hc : WCount B.d U β.field (density N) h (Icc a b) n) :
    count β U h a + n = count β U h b := by
  rw [counted_at A,counted_at A,hc.unique (A.count bddAbove_Icc (density_pos _ A.setup.pos))]
  have hd : Disjoint (A.val ⁻¹' Iio a) (A.val ⁻¹' Icc a b) :=
    Set.disjoint_left.mpr fun _ hx hy => hy.1.not_gt hx
  rw [← ncard_union_eq hd (A.finite bddAbove_Iio) (A.finite bddAbove_Icc)]
  congr 1
  ext i
  constructor
  · rintro (hi|hi)
    · exact lt_of_lt_of_le hi hab
    exact hi.2.lt_of_ne (H.ne A i)
  intro hi
  rcases lt_or_ge (A.val i) a with hl|hl
  · exact .inl hl
  exact .inr ⟨hl,le_of_lt hi⟩

lemma Clear.space (H : Clear β U h a) (A : Cluster.Spectrum β U h) :
    ∃ δ > 0, (∀ i, A.val i ∈ Iio a → A.val i ≤ a - δ) ∧
      ∀ i, A.val i ∉ Iio a → a + δ ≤ A.val i := by
  let T := A.val '' (A.val ⁻¹' Iic (a+1))
  have hf : T.Finite := (A.finite bddAbove_Iic).image _
  have ha : a ∈ Tᶜ := fun ⟨i,_,hi⟩ => H.ne A i hi
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hf.isClosed.isOpen_compl.mem_nhds ha)
  have hg (i : ℕ) : min ε 1 ≤ |A.val i - a| := by
    by_contra! hn
    have hh := (lt_min_iff.mp hn)
    have hx : A.val i ∈ ball a ε := by rw [mem_ball,Real.dist_eq]; exact hh.1
    exact he hx ⟨i,show A.val i ≤ a+1 by linarith [(abs_lt.mp hh.2).2],rfl⟩
  refine ⟨_,lt_min hε zero_lt_one,?_,?_⟩
  · intro i hi
    specialize hg i
    rw [abs_of_neg (sub_neg.mpr hi)] at hg
    linarith
  intro i hi
  have hh : a ≤ A.val i := not_lt.mp hi
  specialize hg i
  rw [abs_of_nonneg (sub_nonneg.mpr hh)] at hg
  linarith

end Corner.CutFlow
