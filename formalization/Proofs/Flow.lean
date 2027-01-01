module
public import Waves.Analysis
public import TauCeti.Analysis.ODE.Nonautonomous

/-! Cauchy problems in the two-dimensional phase space of line profiles.
Time truncation allows unbounded coefficients on the full real line. -/

@[expose] public noncomputable section
namespace Tangential
open Set Filter
open scoped NNReal Topology

def LocalLipTime (F : ℝ → Pt → Pt) : Prop :=
  (∀ x, Continuous fun t => F t x) ∧
  ∀ R : ℝ, ∃ K : ℝ≥0, ∀ t ∈ Icc (-|R|) |R|, LipschitzWith K (F t)

namespace LocalLipTime
variable {F : ℝ → Pt → Pt} (h : LocalLipTime F)

def atRadius (F : ℝ → Pt → Pt) (R t : ℝ) := F (max (-|R|) (min t |R|))

lemma eq_val {R t : ℝ} (ht : |t| ≤ |R|) : atRadius F R t = F t := by
  rw [atRadius, min_eq_left (abs_le.mp ht).2, max_eq_right (abs_le.mp ht).1]

include h in
lemma cont (R : ℝ) (x : Pt) : Continuous (fun t => atRadius F R t x) :=
  (h.1 x).comp (show Continuous (fun t : ℝ => max (-|R|) (min t |R|)) by fun_prop)

lemma lip (R t : ℝ) : LipschitzWith (h.2 R).choose (atRadius F R t) :=
  (h.2 R).choose_spec _ ⟨le_max_left _ _,
    max_le (neg_le_self (abs_nonneg _)) (min_le_right _ _)⟩

def solveAt (R : ℝ) (x : Pt) : ℝ → Pt :=
  ODE.nonautonomousSolution (atRadius F R) (h.cont R) (h.lip R) 0 x

def solve (x : Pt) (t : ℝ) := h.solveAt (|t|+1) x t

lemma agree (x : Pt) {R t : ℝ} (ht : |t| ≤ |R|) : h.solve x t = h.solveAt R x t := by
  apply ODE.nonautonomousSolution_eq_of_eqOn
  intro s hs
  have hh : |s| ≤ |t| := abs_le.mpr
    (uIcc_subset_Icc (show (0:ℝ) ∈ Icc (-|t|) |t| from abs_le.mp (by simp))
      (show t ∈ Icc (-|t|) |t| from abs_le.mp le_rfl) hs)
  rw [eq_val (hh.trans (by rw [abs_of_pos (by positivity : 0 < |t|+1)]; linarith)),
    eq_val (hh.trans ht)]

@[simp] lemma solve_zero (x : Pt) : h.solve x 0 = x := ODE.nonautonomousSolution_self ..

lemma solve_deriv (x : Pt) (t : ℝ) : HasDerivAt (h.solve x) (F t (h.solve x t)) t := by
  let R := |t|+1
  have ht : |t| < |R| := by unfold R; rw [abs_of_pos (by positivity : 0 < |t|+1)]; linarith
  have hd : HasDerivAt (h.solveAt R x) (atRadius F R t (h.solveAt R x t)) t :=
    ODE.hasDerivAt_nonautonomousSolution ..
  rw [eq_val ht.le, ← h.agree x ht.le] at hd
  exact hd.congr_of_eventuallyEq
    ((continuous_abs.continuousAt.eventually (gt_mem_nhds ht)).mono fun _ hs => h.agree x hs.le)

lemma solve_cont : Continuous fun x : Pt × ℝ => h.solve x.1 x.2 := by
  rw [continuous_iff_continuousAt]
  intro x
  let R := |x.2| + 1
  have ht : |x.2| < |R| := by unfold R; rw [abs_of_pos (by positivity : 0 < |x.2|+1)]; linarith
  have hc : Continuous fun y : Pt × ℝ => h.solveAt R y.1 y.2 :=
    (ODE.continuous_nonautonomousSolution (atRadius F R) (h.cont R) (h.lip R)).comp
      (continuous_const.prodMk continuous_id)
  exact hc.continuousAt.congr_of_eventuallyEq
    ((continuous_snd.abs.continuousAt.eventually (gt_mem_nhds ht)).mono fun y hy =>
      h.agree y.1 hy.le)

include h in
lemma unique {I : Set ℝ} (hI : I.OrdConnected) {x y : ℝ → Pt}
    (hx : ∀ s ∈ I, HasDerivAt x (F s (x s)) s)
    (hy : ∀ s ∈ I, HasDerivAt y (F s (y s)) s)
    {t : ℝ} (ht : t ∈ I) (he : x t = y t) : EqOn x y I := by
  intro u hu
  let R := max |u| |t|
  have hs := hI.uIcc_subset ht hu
  have hb : uIcc t u ⊆ Icc (-|R|) |R| :=
    uIcc_subset_Icc (abs_le.mp ((le_max_right _ _).trans (le_abs_self R)))
      (abs_le.mp ((le_max_left _ _).trans (le_abs_self R)))
  have aux : ∀ z : ℝ → Pt, (∀ s ∈ I, HasDerivAt z (F s (z s)) s) →
      z u = ODE.nonautonomousSolution (atRadius F R) (h.cont R) (h.lip R) t (z t) u := by
    intro z hz
    refine ODE.eqOn_nonautonomousSolution_of_hasDerivWithinAt _ _ _ ordConnected_uIcc
      left_mem_uIcc ?_ right_mem_uIcc
    intro s hst
    rw [eq_val (abs_le.mpr (hb hst))]
    exact (hz _ (hs hst)).hasDerivWithinAt
  rw [aux x hx, aux y hy, he]

end LocalLipTime
end Tangential

