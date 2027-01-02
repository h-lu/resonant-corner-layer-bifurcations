module
public import Resonant.Control.Origin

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
variable {hh : Down H} {P Q : ℕ → Controls → ℝ → X}
  {R : ℕ → Controls → ℝ → Y} {S : ℕ → Controls → ℝ → ℝ}
  {W : ℕ → Controls → ℝ → X →L[ℝ] Y} {s : ℕ → ℝ}

lemma scale_time (c : ℝ) (f : ℝ → X) (k : ℕ) :
    iteratedDeriv k (fun t => f (c*t)) = fun t => c^k • iteratedDeriv k f (c*t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    funext t
    rw [iteratedDeriv_succ,ih,deriv_fun_const_smul_field,deriv_comp_mul_left,
      iteratedDeriv_succ,pow_succ,smul_smul]

lemma scale_center (c : ℝ) (f : ℝ → X) (k : ℕ) :
    iteratedDeriv k (fun t => f (c*t)) 0 = c^k • iteratedDeriv k f 0 := by
  simp only [scale_time,mul_zero]

lemma Regular.clock (h : Regular P) (s : ℕ → ℝ) :
    Regular (fun i r t => P i r (s i*t)) := by
  filter_upwards [h] with i hi r u hr hu
  filter_upwards [hi r u hr hu] with a ha
  exact ContDiffAt.comp (f := fun t => s i*t) 0 (by rw [mul_zero]; exact ha)
    (contDiffAt_const.mul contDiffAt_id)

lemma Track.clock (h : Track hh P) (hs : Poly H (fun i _ => s i)) :
    Track hh (fun i r t => P i r (s i*t)) := by
  refine Track.mk hh (h.regular.clock s) fun k => ?_
  simp only [scale_center]
  exact (h.poly k).smul (hs.pow hh k) hh

lemma Track.divide_clock (h : Track hh P) (hs : Poly H (fun i _ => s i))
    (hn : ∀ i, s i ≠ 0) (he : Poly H (fun i r => (s i)⁻¹ • P i r 0)) :
    Track hh (fun i r t => (s i)⁻¹ • P i r (s i*t)) := by
  apply Track.mk
  · filter_upwards [h.regular.clock s] with i hi r u hr hu
    exact (hi r u hr hu).mono fun _ ha => contDiffAt_const.smul ha
  intro k
  cases k with
  | zero => simpa only [iteratedDeriv_zero,mul_zero] using he
  | succ k =>
    simp only [iteratedDeriv_fun_const_smul_field,scale_center,smul_smul,
      pow_succ',inv_mul_cancel_left₀ (hn _)]
    exact (h.poly (k+1)).smul (hs.pow hh k) hh

lemma Track.unscale {g : ℕ → Controls → ℝ → X}
    (h : Track hh (fun i r t => g i r (s i*t))) (k : ℕ) :
    Poly H (fun i r => s i^k • iteratedDeriv k (g i r) 0) := by
  simpa only [scale_center] using h.poly k


end Corner.Control
