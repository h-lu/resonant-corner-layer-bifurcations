module
public import Resonant.ShellLevels.Multiplicity

@[expose] public noncomputable section
namespace Corner.ShellLevels
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}
open ShellRadial
variable {φ η : Line} {j : ℕ}
open Angular RadialGround RadialGap
variable {δ : ℝ} {κ : Line → ℝ}
namespace System
variable (S : System N h F V₀ δ)

lemma below (hl : S.val l < δ) {μ : ℝ} (hm : Level (shell N) h F μ) :
    μ < S.val l ↔ ∃ m < l, μ = S.val m := by
  constructor
  · intro h
    obtain ⟨m,he⟩ := S.level (h.trans hl) hm
    exact ⟨m,S.strict.lt_iff_lt.mp (he ▸ h),he⟩
  rintro ⟨m,hlt,rfl⟩
  exact S.strict hlt

open Reduce

lemma preimage (A : Resolution (base N S.dim) h F) (hl : S.val (l+1) < δ) :
    A.val ⁻¹' Iio (S.val (l+1)) = (A.val ⁻¹' Iio (S.val l)) ∪ (A.val ⁻¹' {S.val l}) := by
  ext i
  change A.val i < S.val (l+1) ↔ A.val i < S.val l ∨ A.val i = S.val l
  rw [← le_iff_lt_or_eq]
  constructor
  · intro h
    obtain ⟨m,hm,he⟩ := (S.below hl ⟨_,A.mode i⟩).mp h
    rw [he]
    exact S.strict.monotone (by omega)
  intro h
  exact h.trans_lt (S.strict (Nat.lt_succ_self _))

theorem count (hl : S.val l < δ) : Count (shell N) h F (Iio (S.val l)) (offset N l) := by
  obtain ⟨A⟩ := resolution (base N S.dim) S.pos S.regular
  have he : (A.val ⁻¹' Iio (S.val l)).ncard = offset N l := by
    induction l with
    | zero =>
      have h : A.val ⁻¹' Iio (S.val 0) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨m,hm,_⟩ := (S.below hl ⟨_,A.mode i⟩).mp hi
        omega
      rw [h,ncard_empty,Homogeneous.offset_zero S.dimension]
    | succ l ih =>
      have ht := (S.strict (Nat.lt_succ_self l)).trans hl
      have hc := S.multiplicity ht
      have hm : (A.val ⁻¹' {S.val l}).ncard = Homogeneous.dim N l :=
        (A.count bddAbove_singleton).unique hc
      have hd : Disjoint (A.val ⁻¹' Iio (S.val l)) (A.val ⁻¹' {S.val l}) :=
        disjoint_left.mpr fun _ hi hj => (show _ < _ from hi).ne hj
      rw [S.preimage A hl,ncard_union_eq hd (A.finite bddAbove_Iio)
        (A.finite bddAbove_singleton),ih ht,hm,Homogeneous.offset_step S.dimension]
  rw [← he]
  exact A.count bddAbove_Iio

theorem count_closed (hl : S.val l < δ) :
    Count (shell N) h F (Iic (S.val l)) (offset N (l+1)) := by
  obtain ⟨A⟩ := resolution (base N S.dim) S.pos S.regular
  have h₁ : (A.val ⁻¹' Iio (S.val l)).ncard = offset N l :=
    (A.count bddAbove_Iio).unique (S.count hl)
  have h₂ : (A.val ⁻¹' {S.val l}).ncard = Homogeneous.dim N l :=
    (A.count bddAbove_singleton).unique (S.multiplicity hl)
  have hd : Disjoint (A.val ⁻¹' Iio (S.val l)) (A.val ⁻¹' {S.val l}) :=
    disjoint_left.mpr fun _ hi hj => (show _ < _ from hi).ne hj
  have h := A.count (bddAbove_Iic (a := S.val l))
  rw [← Iio_union_right,preimage_union,ncard_union_eq hd (A.finite bddAbove_Iio)
    (A.finite bddAbove_singleton),Iio_union_right,h₁,h₂,← Homogeneous.offset_step S.dimension] at h
  exact h

end System



namespace System
variable (S : System N h F V₀ δ)

theorem gap (he : Level (shell N) h F μ) (hn : μ ≠ S.val l) :
    min (δ - S.val l) (4/9 * (h^2*l)) ≤ |μ-S.val l| := by
  rcases lt_or_ge μ δ with hμ|hμ
  · obtain ⟨j,hj⟩ := S.level hμ he
    apply min_le_of_right_le
    rw [hj]
    rcases lt_or_gt_of_ne (show j ≠ l from fun h => hn (h ▸ hj)) with h|h
    · rw [abs_of_neg (sub_neg.mpr (S.strict h)),neg_sub]
      exact S.separation h
    rw [abs_of_pos (sub_pos.mpr (S.strict h))]
    exact le_trans (by gcongr) (S.separation h)
  apply min_le_of_left_le
  exact (show δ - S.val l ≤ μ - S.val l by linarith).trans (le_abs_self _)

end System


end Corner.ShellLevels
