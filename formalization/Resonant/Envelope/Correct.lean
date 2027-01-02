module
public import Resonant.Envelope.Rapid

@[expose] public noncomputable section
namespace Corner.Envelope
open Set Filter Topology Metric MeasureTheory TopologicalSpace NormalODE
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g u a : Line} {v : Normal} {M : Cylinder}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {l q : ℤ}


def applyNormal (v : Normal) (f : Line) (z : ℝ) := Corner.A v.lower f z + v.a*f z
def tilt (v : Normal) : ℝ → Line := fun _ z => z * v.φ z
def dilation (v : Normal) : ℝ → Line := fun _ z => z * (z * v.φ z)

lemma dilation_rapid (hv : Calibrated v) : Pulse (dilation v) := (base hv).times.times

lemma kernel (hv : Calibrated v) (z : ℝ) : applyNormal v v.φ z = 0 := by
  rw [applyNormal,hv.mode.2.2.2]
  ring

lemma dilation_eq (hv : Calibrated v) (x z : ℝ) :
    applyNormal v (dilation v x) z = -2 * (v.φ z + 2*z*deriv v.φ z) := by
  have h (s : ℝ) := ((hv.smooth.differentiable (by simp)) s).hasDerivAt
  have h₁ := ((contDiff_infty_iff_deriv.mp hv.smooth).2.differentiable (by simp) z).hasDerivAt
  have he : deriv (dilation v x) = fun s =>
      1 * (s * v.φ s) + s * (1 * v.φ s + s * deriv v.φ s) :=
    funext fun s => ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).mul (h s))).deriv
  have hf := (((hasDerivAt_id' z).mul (h z)).const_mul 1).add
    ((hasDerivAt_id' z).mul (((h z).const_mul 1).add ((hasDerivAt_id' z).mul h₁)))
  simp only [Pi.add_def,Pi.mul_def] at hf
  have hx := kernel hv z
  simp only [applyNormal,Corner.A,iteratedDeriv_succ,iteratedDeriv_zero] at hx ⊢
  rw [he,hf.deriv,dilation]
  linear_combination z^2 * hx

structure Corrections (v : Normal) (M : Cylinder) (U V : ℝ → Line) : Prop where
  beta : Smooth (betaZero v M)
  direct : Response v (remainder v (row v.φ * potential M)) U
  slope : Response v (tilt v) V

theorem corrections (hv : Calibrated v) (hm : ModelSmooth M) (hf : Symbolic 2 (first M)) :
    ∃ U V, Corrections v M U V := by
  obtain ⟨U,hU⟩ := projected hv ((base hv).mul (pot hm hf))
  have ht : Pulse (tilt v) := (base hv).times
  obtain ⟨V,hV⟩ := solve hv ht (odd hv ht (fun _ z => by simp [tilt,hv.even z]))
  exact ⟨U,V,beta hv hm hf,hU,hV⟩

lemma Corrections.potential_eq (H : Corrections v M U V) (x z : ℝ) :
    applyNormal v (U x) z = (2*M.a x^2*M.first z x - betaZero v M x) * v.φ z := by
  rw [applyNormal,Corner.A,H.direct.eq,remainder,coeff_eq]
  simp only [Pi.mul_apply,row,potential]
  ring

lemma Corrections.tilt_eq (H : Corrections v M U V) (x z : ℝ) :
    applyNormal v (V x) z = z * v.φ z := H.slope.eq x z

theorem plane {d : Data 2} {D : Set (E 2)} (hv : Calibrated v) (hd : Geometry d)
    (hD : Label d D) (hm : PlaneModel v d D M) :
    ∃ U V, Corrections v M U V := corrections hv hm.1 (first_symbol hv hd hD hm)


end Corner.Envelope
