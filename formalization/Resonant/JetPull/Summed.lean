module
public import Resonant.JetPull.Uniform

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


variable {M : Cylinder} {L : Coeff N}

/-- Exact realization of the cylinder potential from one reference. -/
def Exact (d : Data N) (U : Family N) (L : Coeff N) (g : Angles → E N)
    (M : Cylinder) :=
  (∀ w : Slot, M.first w.1 w.2.1 = L 1 (g w.2) (M.a w.2.1 * w.1)) ∧
  (∀ t, ∀ w : Slot, M.potential t w.1 w.2.1 = observed d U g M.a t w)

theorem summed (H : Shared.Pair v d e D S T U V) (hv : Calibrated v)
    (P : Panel d D g M.a) (hL : Expansion v d S U L) (hm : Exact d U L g M) :
    Summed v M e T V (Function.curry g) := by
  constructor
  · intro J hJ z x φ
    exact (hm.1 (z,x,φ)).trans (congrFun
      (H.coefficients hv hL hJ 1 (g (x,φ)) (P.mem _)) _)
  intro n k K _
  refine ⟨1,one_pos,?_⟩
  filter_upwards [uniform H hv P n k K] with h hh z hz x φ
  rw [one_mul]
  convert hh (z,x,φ) hz using 3
  funext w
  rw [gap]
  apply congrArg (fun f => logD k f h)
  funext t
  exact congrArg₂ (· - ·) (hm.2 t w) rfl

end Corner.JetPull
