module
public import Corner.Normal

@[expose] public noncomputable section
namespace Corner.RefBuild
set_option autoImplicit false
variable {h : ℝ}

lemma log_one {V : Line} (hv : DifferentiableAt ℝ V h) :
    logD 1 V h = h * deriv V h := by
  rw [logD,iteratedDeriv_one]
  have hd := hv.hasDerivAt
  have hh : HasDerivAt (fun t => h * Real.exp t) h (0:ℝ) := by
    simpa using (Real.hasDerivAt_exp 0).const_mul h
  have he : HasDerivAt V (deriv V h) (h * Real.exp 0) := by simpa
  exact (he.comp 0 hh).deriv.trans (mul_comm ..)

end Corner.RefBuild
