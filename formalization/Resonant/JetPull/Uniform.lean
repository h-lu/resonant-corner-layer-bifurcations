module
public import Resonant.JetPull.Cancel

@[expose] public noncomputable section
namespace Corner.JetPull
open Set Filter Topology Metric MeasureTheory TopologicalSpace Away Mixed Isolate
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 430000
variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x y : X} {f : X → Y} {R : Regime ι} {a w : ι → X} {F : ι → X → Y} {G : ι → Y → Z}
  {n k : ℕ} {b : Bool} {M r h : ℝ}
open Physical Folds Crossing Outside
variable {N : ℕ} {d e : Data N} {B : Base N} {v : Normal} {D S T : Set (E N)}
  {U V : Family N} {σ : ι → ℝ} {ξ : ι → E N}
variable {A : Line} {g : ℝ × ℝ → E N}
variable {p : ι → Space} {u : ι → Slot}

def observed (d : Data N) (U : Family N) (g : Angles → E N) (A : Line) (h : ℝ) (w : Slot) :=
  Corner.Z d U h (d.atR (g w.2) (h * A w.2.1 * w.1))

def gap (d e : Data N) (U V : Family N) (g : Angles → E N) (A : Line)
    (j : ℕ) (h : ℝ) (w : Slot) :=
  logD j (fun t => observed d U g A t w - observed e V g A t w) h

lemma observed_field (d : Data N) (U : Family N) (g : Angles → E N) (A : Line)
    (R : Regime ι) (i : ι) (t : ℝ) (q : Slot) :
    observed d U g A (timeH (R.h i) t) q = field d U g A R i (t,q) := by
  rw [observed,mul_assoc]
  rfl

lemma gap_cost (H : Shared.Pair v d e D S T U V) (hv : Calibrated v)
    (P : Panel d D g A) (ht : Tube R u) (n k : ℕ) :
    Cost R true (fun i => iteratedFDeriv ℝ n (gap d e U V g A k (R.h i)) (u i)) := by
  apply (time_cost (n := n) (k := k) (path H hv P ht (n+k))).congr
  refine Eventually.of_forall fun i => congrArg (fun f => iteratedFDeriv ℝ n f (u i)) ?_
  funext w
  rw [gap,logD]
  apply congrArg (fun f => iteratedDeriv k f 0)
  funext t
  exact congrArg₂ (· - ·) (observed_field d U g A R i t w) (observed_field e V g A R i t w)

def small : Regime ℝ := ⟨𝓝[>] 0,id,tendsto_id⟩

theorem uniform (H : Shared.Pair v d e D S T U V) (hv : Calibrated v)
    (P : Panel d D g A) (n k : ℕ) (K : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ w : Slot, |w.1| ≤ 2*Rlog h →
      ‖iteratedFDeriv ℝ n (gap d e U V g A k h) w‖ ≤ h^K := by
  apply along (R := small)
    (P := fun h (w : Slot) => |w.1| ≤ 2*Rlog h)
  · exact Eventually.of_forall fun h => ⟨(0,0,0),by
      rw [abs_zero,Rlog]
      exact mul_nonneg (by norm_num) (sq_nonneg _)⟩
  intro u hu
  exact gap_cost (R := small) (u := u) H hv P hu n k K

end Corner.JetPull
