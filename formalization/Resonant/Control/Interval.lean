module
public import Resonant.Control.Drift

@[expose] public noncomputable section
namespace Corner.Control
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F G : Controls → X} {A : Controls → X →L[ℝ] Y} {U : Controls → Y}
  {a b c C K L h : ℝ} {H : ℕ → ℝ} {n i : ℕ}
  {f g : ℕ → Controls → X} {u : ℕ → Controls → Y} {T : ℕ → Controls → X →L[ℝ] Y}
open Directional
variable {t r x y p q : ℝ} {I : Set ℝ} {m : ℝ → Line}
  {P : ℕ → Controls → Line} {hh : Down H}

lemma smooth_iterated {g : Line} (hg : ContDiffAt ℝ ∞ g t) (n : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv n g) t := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))

def Interval (hh : Down H) (p : ℝ) (P : ℕ → Controls → Line) :=
  ∀ n, Tame (indexed hh ControlLine) p n (along P)

namespace Interval

lemma first (hP : Interval hh p P) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ r u, Box r → Box u →
      FirstBound (timeBox (H i) p) (fun a => iteratedDeriv n (P i (move r u a)))
        (C*H i^(-C)) := by
  obtain ⟨C,hC,h⟩ := ((hP n).each n le_rfl).out
  refine ⟨C,hC,?_⟩
  filter_upwards [indexed_iff.mp h] with i hi r u hr hu
  exact hi (⟨r,hr⟩,⟨u,hu⟩)

lemma regular (hP : Interval hh p P) :
    ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∀ᶠ a in 𝓝 (0:ℝ),
      ∀ t ∈ timeBox (H i) p, ContDiffAt ℝ ∞ (P i (move r u a)) t := by
  filter_upwards [indexed_iff.mp (hP 0).reg] with i hi r u hr hu
  exact hi (⟨r,hr⟩,⟨u,hu⟩)

lemma drift (hP : Interval hh p P) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ x ∈ timeBox (H i) p, ∀ y ∈ timeBox (H i) p,
      Bound (fun r => iteratedDeriv n (P i r) x - iteratedDeriv n (P i r) y)
        ((1+C*H i^(-C))*|x-y|) := by
  obtain ⟨_,_,h₁⟩ := hP.first n
  obtain ⟨C,hC,h₂⟩ := hP.first (n+1)
  refine ⟨C,hC,?_⟩
  filter_upwards [h₁,h₂,hP.regular] with i hi hj hk x hx y hy r hr
  simp only [iteratedDeriv_succ] at hj
  have hd (u : Controls) (hu : Box u) := difference (convex_Icc _ _) hx hy
    ((hk r u hr hu).mono fun _ ha t ht =>
      (smooth_iterated (ha t ht) n).differentiableAt (by simp)) (hi r u hr hu) (hj r u hr hu)
  simp only [FiniteMean.move_zero,Real.norm_eq_abs] at hd
  exact ⟨(hd r hr).1,fun u hu => (hd u hu).2⟩

end Interval


end Corner.Control
