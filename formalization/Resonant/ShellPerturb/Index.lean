module
public import Resonant.ShellPerturb.Amplitude

@[expose] public noncomputable section
namespace Corner.ShellPerturb
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}
open Shell ShellInvariant ShellLevels RadialGround SeedEstimate
variable {χ η f g : Line} {I : ℝ} {D : Built v (0 : Field N) R} {H : Built v (seed N k I χ) U}
  {hd : Geometry ((shell N).mean p)} {hN : 2 ≤ N}
open Angular Harmonic ShellRadial
variable {S : System N h (R h) f δ} {Y W : Field N}
variable {γ ρ τ ξ β : ℝ}


lemma occurs (A : Resolution B h u) (hl : Level B.d h u a) :
    ∃ i, A.val i = a := by
  obtain ⟨φ,hφ⟩ := hl
  have hn : 1 ≤ (A.val ⁻¹' {a}).ncard :=
    (A.count bddAbove_singleton).2 ⟨fun _ => a,fun _ => φ,fun _ => ⟨rfl,hφ⟩,
      fun _ _ hij => (hij (Subsingleton.elim ..)).elim⟩
  exact (Set.ncard_pos (A.finite bddAbove_singleton)).mp hn

lemma first (A : Resolution B h u) (hc : Count B.d h u (Iio μ) n)
    (hl : Level B.d h u μ) : A.val n = μ := by
  obtain ⟨i,hi⟩ := occurs A hl
  have hn : n ≤ i := not_lt.mp fun h => ((before A hc).mpr h).ne hi
  exact le_antisymm ((A.spec.mono hn).trans_eq hi) (not_lt.mp fun h =>
    (lt_irrefl n) ((before A hc).mp h))

structure Isolated (A : Resolution B h u) (n : ℕ) (γ : ℝ) : Prop where
  below : ∀ i, i < n → A.val i + γ ≤ A.val n
  above : ∀ i, n < i → A.val n + γ ≤ A.val i

namespace Isolated
variable {A : Resolution B h u} (H₀ : Isolated A n γ)
include H₀

lemma gap (hl : Level B.d h u b) (hb : b ≠ A.val n) : γ ≤ |b-A.val n| := by
  obtain ⟨i,rfl⟩ := occurs A hl
  rcases lt_or_gt_of_ne (show i ≠ n from fun h => hb (congrArg _ h)) with hi|hi
  · linarith [H₀.below _ hi, neg_le_abs (A.val i-A.val n)]
  linarith [H₀.above _ hi,le_abs_self (A.val i-A.val n)]

lemma single (hg : 0 < γ) : Count B.d h u {A.val n} 1 := by
  have he : A.val ⁻¹' {A.val n} = {n} := by
    ext i
    change A.val i = A.val n ↔ i = n
    refine ⟨fun hi => ?_,congrArg _⟩
    rcases lt_trichotomy i n with h|h|h
    · linarith [H₀.below _ h]
    · exact h
    linarith [H₀.above _ h]
  have hc := A.count (bddAbove_singleton (a := A.val n))
  rwa [he,ncard_singleton] at hc

lemma count (hg : 0 < γ) : Count B.d h u (Iio (A.val n)) n := by
  have he : A.val ⁻¹' Iio (A.val n) = Iio n := by
    ext i
    change A.val i < A.val n ↔ i < n
    constructor
    · exact fun hi => lt_of_not_ge fun h => hi.not_ge (A.spec.mono h)
    exact fun hi => by linarith [H₀.below _ hi]
  have hc := A.count (bddAbove_Iio (a := A.val n))
  simpa [he] using hc

lemma inertia (hg : 0 < γ) (hz : A.val n = 0) : Inertia B.d h u n 1 := by
  unfold Inertia
  rw [← hz]
  exact ⟨H₀.count hg,H₀.single hg⟩

end Isolated


end Corner.ShellPerturb
