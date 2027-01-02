module
public import Resonant.ShellMoment.Result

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

/-- Growth conditions on a separated line factor. -/
structure Admissible (f : Line) : Prop where
  reg : ContDiff ℝ ∞ f
  growth : ∀ i, PolynomialGrowth (iteratedDeriv i f)

lemma Admissible.poly (hf : Admissible f) : PolynomialGrowth f := by simpa using hf.growth 0

lemma Admissible.const (a : ℝ) : Admissible (fun _ => a) := by
  refine ⟨contDiff_const,fun i => ?_⟩
  cases i with
  | zero => simpa using PolynomialGrowth.const a
  | succ i =>
    rw [show iteratedDeriv (i+1) (fun _ : ℝ => a) = fun _ => 0 by
      ext; simp [iteratedDeriv_const]]
    exact PolynomialGrowth.const 0

lemma Admissible.der (hf : Admissible f) : Admissible (deriv f) :=
  ⟨RadialApprox.smooth_deriv hf.reg,fun i => by
    rw [← iteratedDeriv_succ']; exact hf.growth _⟩

lemma Admissible.add (hf : Admissible f) (hg : Admissible g) : Admissible (f+g) := by
  refine ⟨hf.reg.add hg.reg,fun i => ?_⟩
  have h (x : ℝ) := iteratedDeriv_add (n := i)
    (hf.reg.contDiffAt.of_le (by simp)) (hg.reg.contDiffAt.of_le (by simp)) (x := x)
  rw [show iteratedDeriv i (f+g) = iteratedDeriv i f + iteratedDeriv i g from funext h]
  exact (hf.growth _).add (hg.growth _)

lemma Admissible.smul (hf : Admissible f) (a : ℝ) : Admissible (a • f) := by
  refine ⟨contDiff_const.mul hf.reg,fun i => ?_⟩
  rw [show iteratedDeriv i (a • f) = fun x => a*iteratedDeriv i f x from by
    funext x; exact iteratedDeriv_const_mul_field ..]
  exact (hf.growth _).constant_mul a

lemma Admissible.neg (hf : Admissible f) : Admissible (-f) := by simpa using hf.smul (-1)

lemma Admissible.sub (hf : Admissible f) (hg : Admissible g) : Admissible (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma Admissible.mul (hf : Admissible f) (hg : Admissible g) : Admissible (f*g) := by
  refine ⟨hf.reg.mul hg.reg,fun i => ?_⟩
  induction i generalizing f g with
  | zero =>
    rw [iteratedDeriv_zero]
    exact hf.poly.mul hg.poly
  | succ i ih =>
    have he : deriv (f*g) = deriv f*g + f*deriv g :=
      funext fun x => deriv_mul (hf.reg.differentiable (by simp) x) (hg.reg.differentiable (by simp) x)
    rw [iteratedDeriv_succ',he]
    have h₁ := hf.der.reg.mul hg.reg
    have h₂ := hf.reg.mul hg.der.reg
    have ht : iteratedDeriv i (deriv f*g + f*deriv g) =
        iteratedDeriv i (deriv f*g) + iteratedDeriv i (f*deriv g) := funext fun _ =>
      iteratedDeriv_add (h₁.contDiffAt.of_le (by simp)) (h₂.contDiffAt.of_le (by simp))
    rw [ht]
    exact (ih hf.der hg).add (ih hf hg.der)

lemma admits {m : ℤ} (hy : NormalODE.Both O m Y) (hx : x ∈ O) :
    Admissible (Y x) :=
  ⟨hy.reg.slice hx,fun i => (hy.line i).bound.growth hx⟩

end Corner.SeedSeries
