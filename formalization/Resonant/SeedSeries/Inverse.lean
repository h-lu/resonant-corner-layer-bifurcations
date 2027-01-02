module
public import Resonant.SeedSeries.Admissible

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

def regular : Submodule ℝ Line where
  carrier := {f | Admissible f}
  add_mem' := fun hf hg => Admissible.add hf hg
  zero_mem' := Admissible.const 0
  smul_mem' := fun a _ hf => Admissible.smul hf a

def operator (v : Normal) : regular →ₗ[ℝ] Line where
  toFun u := A v.lower u
  map_add' u w := funext fun s => A_add _
    ((show Admissible u.val from u.property).reg.of_le (by simp))
    ((show Admissible w.val from w.property).reg.of_le (by simp)) s
  map_smul' c u := funext fun s => A_coeff v.lower u c s

lemma injective (hv : Calibrated v) : Function.Injective (operator v) := by
  intro u w he
  have hu : Admissible u.val := u.property
  have hw : Admissible w.val := w.property
  apply Subtype.ext
  exact NormalODE.unshifted_unique hv.lower hv.no_zero
    (f := operator v w) (hu.reg.of_le (by simp)) hu.poly (congrFun he)
    (hw.reg.of_le (by simp)) hw.poly (fun _ => rfl)

/-- Algebraic left inverse. Only the identity on the image is used.
No assertion of solvability on arbitrary forcing terms is needed. -/
structure Retraction (v : Normal) where
  inv : Line →ₗ[ℝ] Line
  valid : ∀ f, Admissible (inv f)
  left : ∀ u, Admissible u → inv (A v.lower u) = u

lemma retract (hv : Calibrated v) : Nonempty (Retraction v) := by
  obtain ⟨J,hJ⟩ := (operator v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (injective hv))
  refine ⟨regular.subtype.comp J,fun f => (J f).property,fun u hu => ?_⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hJ (⟨u,hu⟩ : regular))

lemma Admissible.op (hf : Admissible f) (hv : Admissible v.lower) :
    Admissible (A v.lower f) := by
  have he : A v.lower f = -(deriv (deriv f)) + (fun _ => (2:ℝ)) * v.lower * f := by
    ext s
    simp only [A,iteratedDeriv_succ,iteratedDeriv_zero,Pi.add_apply,Pi.neg_apply,Pi.mul_apply]
  rw [he]
  exact hf.der.der.neg.add (((Admissible.const _).mul hv).mul hf)

lemma lower_reg (hN : 2 ≤ N) (D : Built v (0 : Field N) R) : Admissible v.lower := by
  have hx := RadialApprox.pole_region hN D.B.T
  rw [← lead (geometry hN) D.inner hx]
  exact admits (D.inner.bound 0) hx

end Corner.SeedSeries
