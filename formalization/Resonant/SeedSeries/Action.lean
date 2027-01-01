module
public import Resonant.SeedSeries.Sum

@[expose] public noncomputable section
namespace Corner.SeedSeries
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z F G : E N → Line} {W : Coeff N}
open Shell ShellInvariant
variable {S T P : Field N → Prop} {J : Retraction v}

def solve (J : Retraction v) (Y : E N → Line) := fun x => J.inv (Y x)
def applyA (v : Normal) (Y : E N → Line) := fun x => A v.lower (Y x)

lemma solve_add (J : Retraction v) (Y Z : E N → Line) :
    solve J (Y+Z) = solve J Y + solve J Z := by ext x; simp [solve]
lemma solve_sub (J : Retraction v) (Y Z : E N → Line) :
    solve J (Y-Z) = solve J Y - solve J Z := by ext x; simp [solve]
lemma solve_tensor (J : Retraction v) (p : Field N) (f : Line) :
    solve J (tensor p f) = tensor p (J.inv f) := by ext x; simp [solve,tensor]

lemma Span.solve (hy : Span O S Y) (J : Retraction v) : Span O S (SeedSeries.solve J Y) := by
  induction hy with
  | zero =>
    rw [show SeedSeries.solve J (0 : E N → Line) = 0 from funext (fun _ => map_zero _)]
    exact .zero
  | atom hp hs _ => rw [solve_tensor]; exact .atom hp hs (J.valid _)
  | add _ _ hi hj => rw [solve_add]; exact hi.add hj
  | congr _ he hi => exact hi.congr (fun _ hx => congrArg J.inv (he hx))

lemma apply_add (hy : Span O S Y) (hz : Span O T Z) (v : Normal) :
    EqOn (applyA v (Y+Z)) (applyA v Y + applyA v Z) O := by
  intro x hx
  exact funext fun s => A_add _ ((hy.at_point hx).reg.of_le (by simp))
    ((hz.at_point hx).reg.of_le (by simp)) s

lemma apply_tensor (v : Normal) (p : Field N) (f : Line) :
    applyA v (tensor p f) = tensor p (A v.lower f) :=
  funext fun x => funext fun s => A_coeff _ _ (p x) s

lemma Span.applyA (hy : Span O S Y) (hv : Admissible v.lower) :
    Span O S (SeedSeries.applyA v Y) := by
  induction hy with
  | zero =>
    have he : SeedSeries.applyA v (0 : E N → Line) = 0 := by
      ext x s
      simp [SeedSeries.applyA,A]
    rw [he]
    exact .zero
  | atom hp hs hf => rw [apply_tensor]; exact .atom hp hs (hf.op hv)
  | add h₁ h₂ hi hj => exact (hi.add hj).congr (apply_add h₁ h₂ v)
  | congr _ he hi => exact hi.congr (fun _ hx => congrArg (A v.lower) (he hx))

lemma solve_actual (J : Retraction v) (hy : ∀ x ∈ O, Admissible (Y x))
    (he : EqOn (applyA v Y) Z O) : EqOn Y (solve J Z) O := by
  intro x hx
  rw [solve,← he hx,applyA,J.left _ (hy x hx)]

lemma lift_actual (J : Retraction v) (hy : ∀ x ∈ O, Admissible (Y x))
    (he : EqOn (applyA v Y) Z O) (hz : Span O S Z) : Span O S Y :=
  (hz.solve J).congr (solve_actual J hy he)

end Corner.SeedSeries
