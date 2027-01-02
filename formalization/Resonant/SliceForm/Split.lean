module
public import Resonant.SliceForm.Differentiate

@[expose] public noncomputable section
namespace Corner.SliceForm
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
open NormalGap
variable {W : Coeff N} {P Q : Line} {K H : ℝ}
open RayForm
variable {z e ξ ζ : E N} {p m b₀ : Field N} {F G : E N → Line}

def field (d : Data N) (h : ℝ) (y : E N) (u : Field N) (r : ℝ) :=
  (h * halfJac d y r) • flat d y u r

def left (v : Normal) (d : Data N) (χ : Line) (h : ℝ) (y : E N) (r : ℝ) :=
  halfJac d y r • tang d y (fun z => kernel v d χ h z r)

def right (v : Normal) (d : Data N) (χ : Line) (h : ℝ) (y : E N) (r : ℝ) :=
  (halfJac d y r)⁻¹ • tang d y (fun z => shape v d χ h z r * halfJac d z r)

def val (d : Data N) (y : E N) (u : Field N) (r : ℝ) :=
  halfJac d y r * trace d y u r

lemma field_cont (hd : Geometry d) (hy : y ∈ d.surface) (hu : ClassicalField d u) :
    ContinuousOn (field d h y u) (window d) :=
  (continuous_const.mul (half_cont d y)).continuousOn.smul (flat_cont hd hy hu)

lemma val_cont (hd : Geometry d) (hy : y ∈ d.surface) (hu : ClassicalField d u) :
    ContinuousOn (val d y u) (window d) :=
  (half_cont d y).continuousOn.mul (trace_local hd hy hu).cont

lemma left_cont (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) : ContinuousOn (left v d χ h y) (window d) :=
  (half_cont d y).continuousOn.smul (along_kernel hv hd hy hc h).cont

lemma right_cont (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) : ContinuousOn (right v d χ h y) (window d) :=
  ((half_cont d y).continuousOn.inv₀ (fun _ hr => (half_pos hd hy hr).ne')).smul
    ((along_shape hv hd hy hc h).prod (along_half hd hy)).cont

lemma away (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hy : y ∈ d.surface) (ho : y ∉ D) (hc : Cut χ d.r₀) (hh : 0 < h)
    (hψ : ClassicalField d ψ) (hr : r ∈ window d) :
    field d h y ψ r = field d h y (rest T D v χ h ψ) r := by
  unfold field
  exact congrArg (_ • ·) (tang_congr hd hy ((along_trace hd hy hψ).diff hr)
    ((along_trace hd hy (rest_reg hv hd T hl hc hh hψ)).diff hr) (by
      filter_upwards [Zoom.same_component hd hy] with z hz hs
      have hm := (Zoom.label_iff hl hy (hz hs)).not.mpr ho
      change trace d z ψ r = trace d z ψ r - trace d z (Compression.project T D v χ h ψ) r
      rw [RayForm.projection T hl hs hr,RayForm.scalar,ite_eq_right hm,mul_zero,sub_zero]))

lemma split (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hy : y ∈ D) (hc : Cut χ d.r₀) (hh : 0 < h)
    (hψ : ClassicalField d ψ) (hr : r ∈ window d) :
    field d h y ψ r = field d h y (rest T D v χ h ψ) r +
      shape v d χ h y r • (h • tang d y (amplitude v d χ h ψ)) +
      (h * amplitude v d χ h ψ y) • left v d χ h y r := by
  have hs := hl.1 hy
  have hf := (along_trace hd hs (rest_reg hv hd T hl hc hh hψ)).diff hr
  have hk := (along_kernel hv hd hs hc h).diff hr
  have ha := amp_diff hv hd hs hc hh hψ
  have he := tang_congr hd hs ((along_trace hd hs hψ).diff hr) (hf.add (hk.mul ha)) (by
    filter_upwards [Zoom.same_component hd hs] with z hz hz'
    have hm := (Zoom.label_iff hl hs (hz hz')).mpr hy
    change trace d z ψ r = trace d z ψ r - trace d z (Compression.project T D v χ h ψ) r +
      kernel v d χ h z r * amplitude v d χ h ψ z
    rw [projected_at T hl hm hr,sub_add_cancel])
  apply ext_inner_right ℝ
  intro e
  have ht := congrArg (fun w => ⟪w,e⟫) he
  simp only [tang_inner,fderiv_add hf (hk.mul ha),add_apply,fderiv_mul hk ha,smul_apply,
    smul_eq_mul] at ht
  simp only [field,left,flat,inner_add_left,real_inner_smul_left,tang_inner]
  unfold trace at ht
  rw [ht]
  unfold kernel
  have hp := (half_pos hd hs hr).ne'
  field_simp
  ring



lemma cross_zero (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hy : y ∈ D) (hc : Cut χ d.r₀) (hh : 0 < h) (hψ : ClassicalField d ψ) (e : E N) :
    let u := rest T D v χ h ψ
    (∫ r in window d, shape v d χ h y r * ⟪e,field d h y u r⟫) =
      -h * ∫ r in window d, val d y u r * ⟪e,right v d χ h y r⟫ := by
  intro u
  have hs := hl.1 hy
  have hu : ClassicalField d u := rest_reg hv hd T hl hc hh hψ
  have hk := (along_shape hv hd hs hc h).prod (along_half hd hs)
  have hf := along_trace hd hs hu
  have hz := (hk.prod hf).zero hd hs (by
    filter_upwards [Zoom.same_component hd hs] with z hz hz'
    exact rest_orth hv hd T hl hc hh hψ z ((Zoom.label_iff hl hs (hz hz')).mpr hy)) e
  have hi := win_int ((shape_cont (h := h) (y := y) hv hc).continuousOn.mul
    ((continuousOn_const (c := e)).inner (𝕜 := ℝ) (field_cont (h := h) hd hs hu)))
  have hj := win_int ((val_cont hd hs hu).mul
    ((continuousOn_const (c := e)).inner (𝕜 := ℝ) (right_cont (h := h) hv hd hs hc)))
  simp only [Pi.mul_def] at hi hj
  rw [neg_mul,eq_neg_iff_add_eq_zero,← integral_const_mul,← integral_add hi (hj.const_mul h)]
  refine Eq.trans ?_ ((congrArg (h * ·) hz).trans (mul_zero _))
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro r hr
  have hp := (half_pos hd hs hr).ne'
  dsimp only
  rw [real_inner_comm _ e,real_inner_comm (right ..) e]
  have ht := tang_mul d (hk.diff hr) (hf.diff hr)
  simp only [Pi.mul_def] at ht
  rw [ht]
  simp only [val,right,field,flat,inner_add_left,real_inner_smul_left,trace]
  field_simp

end Corner.SliceForm
