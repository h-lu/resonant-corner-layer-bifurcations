module
public import Resonant.RankOne.Eigen
public import Corner.Diagrams

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {N : ℕ} {d : Data N} {y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε s x : ℝ} {i j n : ℕ}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


variable {μ : ℝ} {A : Resolution B h f}

/-- The only ordered level in the open spectral interval. -/
structure Alone (A : Resolution B h f) (i : ℕ) (r μ : ℝ) : Prop where
  at_index : A.val i = μ
  small : |μ| < r
  away : ∀ j, j ≠ i → r ≤ |A.val j|

namespace Alone
variable (ha : Alone A i r μ)
include ha

lemma index (j : ℕ) : A.val j = μ ↔ j = i := by
  refine ⟨fun h => by_contra fun hi => ?_,fun h => h ▸ ha.at_index⟩
  exact (ha.small.not_ge ((congrArg abs h) ▸ ha.away j hi))

lemma only : OnlyLevel B.d h f r μ := by
  have he : A.val ⁻¹' {μ} = {i} := Set.ext fun j => ha.index j
  have hg : A.val ⁻¹' Ioo (-r) r = {i} := by
    ext j
    change -r < A.val j ∧ A.val j < r ↔ j = i
    rw [← abs_lt]
    exact ⟨fun hj => by_contra fun hn => hj.not_ge (ha.away _ hn),fun h =>
      by rw [h,ha.at_index]; exact ha.small⟩
  have hc := A.count (bddAbove_singleton (a := μ))
  have hd := A.count (bddAbove_Ioo (a := -r) (b := r))
  rw [he,Set.ncard_singleton] at hc
  rw [hg,Set.ncard_singleton] at hd
  refine ⟨⟨⟨A.fields i,ha.at_index ▸ A.mode i⟩,hc,?_⟩,ha.small,hd⟩
  intro ν hν hn
  obtain ⟨j,rfl⟩ := occurs_of_level A hν
  exact ha.small.trans_le (ha.away j (mt (ha.index j).mpr hn))

lemma below {j : ℕ} (hj : j < i) : A.val j < 0 := by
  have hm : A.val j ≤ A.val i := A.spec.mono hj.le
  rw [ha.at_index] at hm
  rcases le_abs.mp (ha.away j hj.ne) with hh | hh <;> linarith [ha.small,le_abs_self μ,abs_nonneg μ]

lemma above {j : ℕ} (hj : i < j) : 0 < A.val j := by
  have hm : A.val i ≤ A.val j := A.spec.mono hj.le
  rw [ha.at_index] at hm
  rcases le_abs.mp (ha.away j hj.ne') with hh | hh <;> linarith [ha.small,neg_le_abs μ,abs_nonneg μ]

lemma signed : SignedInertia B.d h f i μ := by
  have hneg : A.val ⁻¹' Iio 0 = Iio (i + if μ < 0 then 1 else 0) := by
    ext j
    change A.val j < 0 ↔ j < _
    rcases lt_trichotomy j i with hj|rfl|hj
    · exact iff_of_true (ha.below hj) (by omega)
    · rw [ha.at_index]
      split <;> simp_all
    exact iff_of_false (ha.above hj).not_gt (by split <;> omega)
  have hc := A.count (bddAbove_Iio (a := 0))
  rw [hneg] at hc
  refine ⟨by simpa using hc,?_⟩
  have hz := A.count (bddAbove_singleton (a := 0))
  split
  · rename_i h
    have he : A.val ⁻¹' {0} = {i} := Set.ext fun j => by
      change A.val j = 0 ↔ j = i
      rw [← h]
      exact ha.index j
    rwa [he,Set.ncard_singleton] at hz
  rename_i h
  have he : A.val ⁻¹' {0} = ∅ := by
    ext j
    simp only [mem_preimage,mem_singleton_iff,notMem_empty,iff_false]
    rcases lt_trichotomy j i with hj|rfl|hj
    · exact (ha.below hj).ne
    · exact ha.at_index.trans_ne h
    exact (ha.above hj).ne'
  rwa [he,Set.ncard_empty] at hz
end Alone

end Corner.RankOne
