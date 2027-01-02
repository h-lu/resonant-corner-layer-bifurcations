module
public import Resonant.Basis

/-! Unitary dilations preserve the form domain and transport both versions
of the eigenproblem, including arbitrary weak test functions. -/
@[expose] public noncomputable section
namespace Corner.Dilation
open MeasureTheory Filter Set Topology
open scoped ContDiff
set_option autoImplicit false
variable {r : ℝ} {V f g : Line} {u w : LineJet} {l : ℝ}

def potential (r : ℝ) (V : Line) : Line := fun t => r^2 * V (r*t)
def scale (r : ℝ) (f : Line) : Line := fun t => Real.sqrt r * f (r*t)
def jet (r : ℝ) (u : LineJet) : LineJet :=
  ⟨scale r u.val,fun t => r * scale r u.slope t⟩

lemma potential_cancel (hr : 0 < r) (V : Line) :
    potential r⁻¹ (potential r V) = V := by
  funext t
  simp only [potential,mul_inv_cancel_left₀ hr.ne',← mul_assoc,← mul_pow,inv_mul_cancel₀ hr.ne',
    one_pow,one_mul]

lemma scale_cancel (hr : 0 < r) (f : Line) : scale r (scale r⁻¹ f) = f := by
  funext t
  unfold scale
  rw [inv_mul_cancel_left₀ hr.ne',Real.sqrt_inv,mul_inv_cancel_left₀ (Real.sqrt_pos.2 hr).ne']

lemma jet_cancel (hr : 0 < r) (u : LineJet) : jet r (jet r⁻¹ u) = u := by
  cases u with
  | mk f g =>
    simp only [jet,scale_cancel hr]
    congr 1
    funext t
    simp only [scale,inv_mul_cancel_left₀ hr.ne',Real.sqrt_inv]
    have hs := (Real.sqrt_pos.mpr hr).ne'
    field_simp

lemma integral (hr : 0 < r) (f : Line) : (∫ x, r * f (r*x)) = ∫ x, f x := by
  rw [integral_const_mul,Measure.integral_comp_mul_left,smul_eq_mul,abs_of_pos (inv_pos.mpr hr),
    mul_inv_cancel_left₀ hr.ne']

lemma square (hr : 0 < r) (f : Line) : (∫ t, scale r f t ^ 2) = ∫ t, f t ^ 2 := by
  simp only [scale,mul_pow,Real.sq_sqrt hr.le]
  exact integral hr (fun t => f t^2)

lemma product (hr : 0 < r) (f g : Line) :
    (∫ t, scale r f t * scale r g t) = ∫ t, f t * g t := by
  refine Eq.trans ?_ (integral hr (fun t => f t*g t))
  apply integral_congr_ae
  filter_upwards with t
  unfold scale
  rw [mul_mul_mul_comm,← sq,Real.sq_sqrt hr.le]

lemma mem (hr : 0 < r) (hf : MemLp f 2 volume) : MemLp (scale r f) 2 volume := by
  have hm : AEStronglyMeasurable (fun t => f (r*t)) volume :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul _ hr.ne')
  have hh : MemLp (fun t => f (r*t)) 2 volume :=
    (memLp_two_iff_integrable_sq hm).mpr (hf.integrable_sq.comp_smul hr.ne')
  exact hh.const_mul _

lemma same (hr : 0 < r) (h : u.same w) : (jet r u).same (jet r w) := by
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hr.ne'
  refine ⟨?_,?_⟩
  · filter_upwards [hq.ae h.1] with x hx
    exact congrArg (fun y => Real.sqrt r * y) hx
  · filter_upwards [hq.ae h.2] with x hx
    exact congrArg (fun y => r * (Real.sqrt r * y)) hx

lemma derivative (hf : Differentiable ℝ f) (r : ℝ) :
    deriv (scale r f) = fun t => r * scale r (deriv f) t := by
  funext x
  have h := (hf (r*x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul r)
  change deriv (fun t => Real.sqrt r * (f ∘ (fun t => r*t)) t) x = _
  rw [(h.const_mul (Real.sqrt r)).deriv]
  unfold scale
  ring

lemma jet_line (hf : Differentiable ℝ f) (r : ℝ) : jet r (lineJet f) = lineJet (scale r f) := by
  simp only [jet,lineJet,derivative hf]

lemma second (hf : ContDiff ℝ 2 f) (r x : ℝ) :
    iteratedDeriv 2 (scale r f) x = r^2 * scale r (iteratedDeriv 2 f) x := by
  have h₁ := hf.differentiable (by decide)
  have h₂ := (show ContDiff ℝ (1+1) f from hf).deriv'.differentiable (by decide)
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,derivative h₁]
  have hd : Differentiable ℝ (scale r (deriv f)) :=
    (h₂.comp ((differentiable_const r).mul differentiable_id)).const_mul (Real.sqrt r)
  rw [((hd x).hasDerivAt.const_mul r).deriv,derivative h₂]
  ring

lemma classical (hr : 0 < r) (hf : LineMode V l f) :
    LineMode (potential r V) (r^2*l) (scale r f) := by
  have hs := hf.1
  refine ⟨contDiff_const.mul (hs.comp (contDiff_const.mul contDiff_id)),
    (mem hr hf.mem).integrable_sq, (square hr f).trans hf.2.2.1,fun t => ?_⟩
  unfold A
  rw [second hf.1]
  unfold scale potential
  have hh := hf.2.2.2 (r*t)
  unfold A at hh
  linear_combination (r^2 * Real.sqrt r) * hh

lemma domain (hr : 0 < r) (hu : LineDomain u) : LineDomain (jet r u) := by
  refine ⟨mem hr hu.1,(mem hr hu.2.1).const_mul _,?_,fun φ hφ hc => ?_⟩
  · have hi := hu.2.2.1.comp_smul hr.ne'
    simp only [smul_eq_mul,abs_mul,abs_of_pos hr] at hi
    simp only [jet,scale,mul_pow,Real.sq_sqrt hr.le]
    simpa only [mul_left_comm r, mul_assoc] using hi
  · let ψ : Line := fun t => φ (r⁻¹*t)
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_const.mul contDiff_id)
    have hψ' : HasCompactSupport ψ := hc.comp_smul (inv_ne_zero hr.ne')
    have he := hu.2.2.2 ψ hψ hψ'
    have hd (t : ℝ) : deriv ψ (r*t) = deriv φ t * r⁻¹ := by
      have h := (hφ.differentiable (by simp) (r⁻¹*(r*t))).hasDerivAt.comp
        (r*t) ((hasDerivAt_id' (r*t)).const_mul r⁻¹)
      exact h.deriv.trans (by rw [mul_one,inv_mul_cancel_left₀ hr.ne'])
    let F := fun t => u.val t * deriv ψ t + u.slope t * ψ t
    have ht : (∫ t, Real.sqrt r * (r * F (r*t))) = 0 := by
      rw [integral_const_mul,integral hr,show (∫ t, F t) = 0 from he,mul_zero]
    refine Eq.trans ?_ ht
    apply integral_congr_ae
    filter_upwards with t
    unfold F
    rw [hd]
    simp only [jet,scale,ψ,inv_mul_cancel_left₀ hr.ne']
    field_simp

lemma form (hr : 0 < r) (V : Line) (u w : LineJet) :
    lineForm (potential r V) (jet r u) (jet r w) = r^2 * lineForm V u w := by
  let F := fun t => u.slope t * w.slope t + 2 * V t * u.val t * w.val t
  have he : r^2 * lineForm V u w = ∫ t, r^2 * (r * F (r*t)) := by
    rw [integral_const_mul,integral hr]
    rfl
  rw [he]
  apply integral_congr_ae
  filter_upwards with t
  simp only [jet,scale,potential,F]
  linear_combination (r^2 * (u.slope (r*t) * w.slope (r*t) +
    2 * V (r*t) * u.val (r*t) * w.val (r*t))) * Real.sq_sqrt hr.le

lemma weak (hr : 0 < r) (hu : WeakLineMode V l u) :
    WeakLineMode (potential r V) (r^2*l) (jet r u) := by
  refine ⟨domain hr hu.1,(square hr u.val).trans hu.2.1,fun w hw => ?_⟩
  have h (z : LineJet) (hz : LineDomain z) :
      lineForm (potential r V) (jet r z) (jet r u) =
        r^2*l * ∫ t, (jet r z).val t * (jet r u).val t := by
    rw [form hr,hu.2.2 z hz]
    simp only [jet,product hr,mul_assoc]
  simpa only [jet_cancel hr] using h _ (domain (inv_pos.mpr hr) hw)

end Corner.Dilation
