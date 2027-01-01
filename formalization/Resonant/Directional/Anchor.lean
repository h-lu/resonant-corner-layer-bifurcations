module
public import Resonant.Directional.Output

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ : ℝ}


variable {χ₀ : ι → ScalarChart N} {F₀ : ι → ℝ → ℂ → ℂ}

def pin {A : Type} (u : ι → A) (v : ι → ℝ → A) (i : ι) (a : ℝ) :=
  if a = 0 then u i else v i a

lemma pin_zero {A : Type} (u : ι → A) (v : ι → ℝ → A) (i : ι) : pin u v i 0 = u i :=
  ite_eq_left rfl

structure Anchor (B : Base N) (R : Regime ι) (L A₀ K T p β : ℝ) (f : ι → RealPath N)
    (χ₀ : ι → ScalarChart N) (F₀ : ι → ℝ → ℂ → ℂ) : Prop extends Room B R L A₀ K T p β f where
  frame : ∀ i, (χ₀ i).toRealChart = (f i).graph 0
  source_spec : ∀ᶠ i in R.l, GraphSpectrum ((f i).data 0) ((f i).ref 0)
    (R.h i) L T p β (χ₀ i) (F₀ i)
  same : ∀ᶠ i in R.l, ∀ t ∈ times R p i,
    (χ₀ i).s =ᶠ[𝓝 t] (chart B R f K i 0).s ∧ F₀ i =ᶠ[𝓝 t] level B R f K i 0

namespace Anchor
variable (s : Anchor B R L A₀ K T p β f χ₀ F₀)
include s

lemma graph :
    ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ),
      (pin χ₀ (chart B R f K) i a).toRealChart = (f i).graph a ∧
      GraphSpectrum ((f i).data a) ((f i).ref a) (R.h i) L T p β
        (pin χ₀ (chart B R f K) i a) (pin F₀ (level B R f K) i a) := by
  filter_upwards [s.source_spec,s.spectrum] with i hi hs
  filter_upwards [hs] with a ha
  by_cases he : a = 0
  · subst a
    rw [pin_zero,pin_zero]
    exact ⟨s.frame _,hi⟩
  · simp only [pin,ite_eq_right he]
    exact ⟨rfl,ha⟩

lemma at_zero {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in R.l, ∀ t ∈ times R p i, |(pin χ₀ (chart B R f K) i 0).s t - 1| ≤ ε := by
  filter_upwards [s.same,s.unit he] with i hi hj t ht
  rw [pin_zero,(hi t ht).1.eq_of_nhds]
  exact hj t ht

lemma scale_bound (k : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ i in R.l, FirstBound (times R p i)
      (fun a => iteratedDeriv k (pin χ₀ (chart B R f K) i a).s) (C * R.h i ^ (-C)) := by
  apply One.out (R := R) (D := times R p)
  apply (s.scale k).congr
  filter_upwards [s.same] with i hi
  exact Eventually.of_forall fun a t ht => by
    by_cases he : a = 0
    · subst a
      rw [pin_zero]
      exact (hi t ht).1.iteratedDeriv_eq k
    · simp only [pin,ite_eq_right he]

lemma hol_bound (k l : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ i in R.l, FirstBound (cylinder R p β i)
      (fun a z => iteratedDeriv k (fun t => iteratedDeriv l (pin F₀ (level B R f K) i a t) z.2) z.1)
      (C * R.h i ^ (-C)) := by
  apply One.out (R := R) (D := cylinder R p β)
  apply (s.hol k l).congr
  filter_upwards [s.same] with i hi
  exact Eventually.of_forall fun a z hz => by
    by_cases he : a = 0
    · subst a
      rw [pin_zero]
      have hh : (fun t => iteratedDeriv l (F₀ i t) z.2) =ᶠ[𝓝 z.1]
          (fun t => iteratedDeriv l (level B R f K i 0 t) z.2) :=
        (hi _ hz.1).2.mono fun _ ht => congrArg (fun g => iteratedDeriv l g z.2) ht
      exact hh.iteratedDeriv_eq k
    · simp only [pin,ite_eq_right he]

end Anchor
end Corner.Directional
