module
public import Resonant.Isolate.Neighbors

@[expose] public noncomputable section
namespace Corner.Isolate
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing
variable {B : Base N} {f g φ ψ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}
open Away
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {z z' f₀ g₀ : ι → X B} {α β : ι → ℝ}

structure Margin (B : Base N) (U : Family N) (h : ℝ) (i : ℕ) (a : ℝ) : Prop where
  reg : At B U h
  pos : 0 < a
  center : |level B U i h| < a/8
  away : ∀ j, j ≠ i → 3*a/4 ≤ |level B U j h|

lemma Margin.gap (hm : Margin B U h i a) (b : ℝ) (hb : Level B.d h (U h) b)
    (hne : b ≠ level B U i h) : 3*a/4 ≤ |b| := by
  obtain ⟨j,rfl⟩ := hm.reg.occurs hb
  exact hm.away j (fun he => hne (by rw [he]))

lemma Margin.equal (hm : Margin B U h i a) (j : ℕ) :
    hm.reg.spectrum.val j = level B U i h ↔ j = i := by
  rw [show hm.reg.spectrum.val j = level B U j h from (hm.reg.level j).symm]
  refine ⟨fun h => by_contra fun hn => ?_,fun h => by rw [h]⟩
  have hh := hm.away j hn
  rw [h] at hh
  linarith [hm.pos,hm.center]

lemma Margin.count (hm : Margin B U h i a) :
    Count B.d h (U h) {level B U i h} 1 := by
  have he : (hm.reg.spectrum.val ⁻¹' {level B U i h}).ncard = 1 :=
    Set.ncard_eq_one.mpr ⟨i,Set.ext fun j => hm.equal j⟩
  exact he ▸ hm.reg.spectrum.count bddAbove_singleton

lemma Margin.below (hm : Margin B U h i a) :
    Count B.d h (U h) (Iio (-(a/2))) i := by
  have h0 := hm.pos
  obtain ⟨hc,hd⟩ := abs_lt.mp hm.center
  have he : hm.reg.spectrum.val ⁻¹' Iio (-(a/2)) = Iio i := by
    ext j
    change hm.reg.spectrum.spec.val j < -(a/2) ↔ j < i
    rw [← hm.reg.level]
    have mono : Monotone (fun n => level B U n h) := by
      intro l m hl
      simp only [hm.reg.level]
      exact hm.reg.spectrum.spec.mono hl
    constructor
    · intro hh
      by_contra! hij
      have hv : level B U i h ≤ level B U j h := mono hij
      linarith
    intro hj
    have hv : level B U j h ≤ level B U i h := mono hj.le
    rcases le_abs.mp (hm.away j hj.ne) with h₁ | h₂ <;> linarith
  have ht := hm.reg.spectrum.count (bddAbove_Iio (a := -(a/2)))
  rw [he] at ht
  simpa using ht

lemma Margin.simple (hm : Margin B U h i a)
    (hv : Fixed (potential B U h) (reduced B U i h) v) (hn : pair B v v = 1) :
    Simple (potential B U h) (reduced B U i h) v := by
  obtain ⟨ψ,hψ,hv⟩ := hm.reg.realize hv hn
  exact simple_of_mode hm.reg hm.count hψ hv

end Corner.Isolate
