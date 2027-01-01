module
public import Resonant.Control.Window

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

variable {v w : Controls → ℝ}

lemma Bound.left (hv : Bound v a) (b : ℝ) :
    Bound (fun r => b*v r) (|b| * a) := Bound.real.mpr (PulsePrep.scale_box (Bound.real.mp hv) b)

lemma Bound.div (hv : Bound v a) (hb : 0 < b) :
    Bound (fun r => v r/b) (a/b) := by
  simpa only [abs_of_pos (inv_pos.mpr hb),← div_eq_inv_mul] using hv.left b⁻¹

lemma Bound.mul (hv : Bound v a) (hw : Bound w b) :
    Bound (fun r => v r*w r) (2*(a*b)) :=
  Bound.real.mpr (PulsePrep.mul_box (Bound.real.mp hv) (Bound.real.mp hw))

lemma Bound.eq (hv : Bound v a) (h : ∀ r, w r = v r) : Bound w a :=
  hv.congr fun _ _ _ _ => Eventually.of_forall fun _ => h _

lemma Bound.constant (hc : |b| ≤ a) : Bound (fun _ => b) a :=
  Bound.const (by rw [Real.norm_eq_abs]; exact hc)


end Corner.Control
