module
public import Resonant.Words.Linear

@[expose] public noncomputable section
namespace Corner.Words
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}


inductive Letter
  | vertical | angle | phase
  deriving DecidableEq

def gen : Letter → Wave → Wave
  | .vertical, f => dz f
  | .angle, f => dx f
  | .phase, f => Complex.I • (along id * f)

def run : List Letter → Wave → Wave
  | [], f => f
  | l::ls, f => gen l (run ls f)

variable {d e : Letter} {s r : List Letter}

lemma gen_rapid (d : Letter) (hf : rapidWave f) : rapidWave (gen d f) := by
  cases d with
  | vertical => exact dz_rapid hf
  | angle => exact dx_rapid hf
  | phase => exact smul_rapid (coord.product hf) _

lemma rapid (s : List Letter) (hf : rapidWave f) : rapidWave (run s f) := by
  induction s with
  | nil => exact hf
  | cons d s ih => exact gen_rapid d ih

lemma gen_add (d : Letter) (hf : rapidWave f) (hg : rapidWave g) :
    gen d (f+g) = gen d f + gen d g := by
  cases d with
  | vertical => exact Ripple.add_z hf hg
  | angle => exact Ripple.add_x hf hg
  | phase => simp only [gen,mul_add,smul_add]

lemma gen_mul (d : Letter) (hf : rapidWave f) (α : ℂ) :
    gen d (α • f) = α • gen d f := by
  cases d with
  | vertical => exact Ripple.smul_z hf _
  | angle => exact Ripple.smul_x hf _
  | phase => rw [gen,gen,mul_smul_comm,smul_comm]

lemma run_add (s : List Letter) (hf : rapidWave f) (hg : rapidWave g) :
    run s (f+g) = run s f + run s g := by
  induction s with
  | nil => rfl
  | cons d s ih => rw [run,ih,gen_add d (rapid s hf) (rapid s hg)]; rfl

lemma run_mul (s : List Letter) (hf : rapidWave f) (α : ℂ) :
    run s (α • f) = α • run s f := by
  induction s with
  | nil => rfl
  | cons d s ih => rw [run,ih,gen_mul d (rapid s hf)]; rfl

lemma run_sub (s : List Letter) (hf : rapidWave f) (hg : rapidWave g) :
    run s (f-g) = run s f - run s g := by
  simpa only [neg_one_smul,← sub_eq_add_neg] using
    (run_add s hf (smul_rapid hg (-1))).trans (congrArg (run s f + ·) (run_mul s hg (-1)))

lemma append (r s : List Letter) (f : Wave) : run (r++s) f = run r (run s f) := by
  induction r with
  | nil => rfl
  | cons d r ih => simp only [List.cons_append,run,ih]

lemma skew (d : Letter) (hf : rapidWave f) (hg : rapidWave g) :
    bracket (gen d f) g + bracket f (gen d g) = 0 := by
  cases d with
  | vertical => exact parts_z hf hg
  | angle => exact parts_x hf hg
  | phase =>
    have he : bracket (along id * f) g = bracket f (along id * g) := by
      unfold bracket
      congr 1
      ext z x : 2
      simp only [Pi.mul_apply,along,star_mul,Complex.star_def,Complex.conj_ofReal]
      ring
    rw [gen,gen,Compass.left_mul (coord.product hf) hg,Quartic.bracket_mul hf (coord.product hg),
      he,Complex.conj_I]
    ring

lemma symmetric (hf : rapidWave f) (p q : Plane) :
    diff p (diff q f) = diff q (diff p f) := by
  funext z x
  have h := hf.1.contDiffAt (x := (z,x))
  have h₁ := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he (p q : Plane) : diff p (diff q f) z x =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (z,x) p q :=
    DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℂ q).hasFDerivAt.comp _
      h₁.hasFDerivAt).fderiv p
  rw [he,he]
  exact h.isSymmSndFDerivAt (by simp) _ _

lemma mixed (hf : rapidWave f) : dz (dx f) = dx (dz f) := by
  rw [dz_eq (dx_rapid hf), dx_eq (dz_rapid hf),dz_eq hf,dx_eq hf,symmetric hf]


end Corner.Words
