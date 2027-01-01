module
public import Resonant.RayForm.Lower
public import Resonant.Reference.Intrinsic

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

def tang (d : Data N) (y : E N) (p : Field N) := Corner.project d y (gradient p y)

def flat (d : Data N) (y : E N) (u : Field N) (r : ℝ) :=
  tang d y (fun z => u (d.atR z r))

lemma symmetry (d : Data N) (y e z : E N) :
    ⟪Corner.project d y e,z⟫ = ⟪e,Corner.project d y z⟫ := by
  rw [Corner.project,Corner.project,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm e (d.normal y),mul_comm]

lemma perp (hd : Geometry d) (hy : y ∈ d.surface) (z : E N) :
    ⟪d.normal y,Corner.project d y z⟫ = 0 := by
  rw [Corner.project,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    normal_norm hd hy]
  ring

lemma contract (hd : Geometry d) (hy : y ∈ d.surface) (z : E N) :
    ‖Corner.project d y z‖ ≤ ‖z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Corner.project,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,normal_norm hd hy,
    mul_one,sq_abs,real_inner_smul_right,real_inner_comm z (d.normal y)]
  nlinarith [sq_nonneg ⟪d.normal y,z⟫]

lemma tang_inner (d : Data N) (y : E N) (p : Field N) (e : E N) :
    ⟪tang d y p,e⟫ = fderiv ℝ p y (Corner.project d y e) := by
  rw [tang,symmetry,inner_gradient_left]

lemma tang_mul (d : Data N) (hp : DifferentiableAt ℝ p y) (hm : DifferentiableAt ℝ m y) :
    tang d y (p*m) = p y • tang d y m + m y • tang d y p := by
  apply ext_inner_right ℝ
  intro e
  simp only [inner_add_left,real_inner_smul_left,tang_inner,fderiv_mul hp hm,add_apply,
    smul_apply,smul_eq_mul]

lemma tang_congr (hd : Geometry d) (hy : y ∈ d.surface)
    (hp : DifferentiableAt ℝ p y) (hm : DifferentiableAt ℝ m y)
    (he : ∀ᶠ z in 𝓝 y, z ∈ d.surface → p z = m z) : tang d y p = tang d y m := by
  obtain ⟨T⟩ := collar hd
  have hc := (T.reg_base hd hy).2.differentiableAt (by decide)
  have ht : p ∘ T.π =ᶠ[𝓝 y] m ∘ T.π := by
    have hh := hc.continuousAt
    rw [ContinuousAt,(T.base hd hy).2] at hh
    filter_upwards [T.near hd hy,hh.eventually he] with z hz hu
    exact hu (RefBuild.foot_mem (T := T) hz)
  apply ext_inner_right ℝ
  intro e
  have h := DFunLike.congr_fun (ht.fderiv_eq (𝕜 := ℝ)) e
  rw [fderiv_comp _ (show DifferentiableAt ℝ p (T.π y) by rwa [(T.base hd hy).2]) hc,
    fderiv_comp _ (show DifferentiableAt ℝ m (T.π y) by rwa [(T.base hd hy).2]) hc,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    RefBuild.foot_deriv hd T hy,(T.base hd hy).2] at h
  rwa [tang_inner,tang_inner]



def Along (d : Data N) (y : E N) (F : E N → Line) :=
  ∀ r ∈ window d, ContDiffAt ℝ 1 (Function.uncurry F) (y,r)

lemma Along.diff (hF : Along d y F) (hr : r ∈ window d) :
    DifferentiableAt ℝ (fun z => F z r) y :=
  ((hF r hr).comp (f := fun z => (z,r)) y (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
    one_ne_zero

lemma Along.prod (hF : Along d y F) (hG : Along d y G) :
    Along d y (fun z r => F z r * G z r) :=
  fun s hs => (hF s hs).mul (hG s hs)

lemma along_shape (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) (h : ℝ) : Along d y (shape v d χ h) :=
  fun r _ => (shape_reg hv hd hc hy h r).of_le (by simp)

lemma along_half (hd : Geometry d) (hy : y ∈ d.surface) : Along d y (halfJac d) :=
  fun _ hr => (joint_reg hd hy hr).of_le (by decide)

lemma along_kernel (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) (h : ℝ) : Along d y (kernel v d χ h) :=
  fun s hs => ((along_shape hv hd hy hc h) s hs).div ((along_half hd hy) s hs)
    (half_pos hd hy hs).ne'

lemma along_trace (hd : Geometry d) (hy : y ∈ d.surface) (hu : ClassicalField d u) :
    Along d y (fun z => trace d z u) :=
  fun r hr => ((hu.1 _ (ray_mem hd hy hr)).of_le (by decide : (1:ℕ∞ω) ≤ 2)).comp (y,r)
    ((RefBuild.atR_smooth hd hy r).of_le (by simp))

lemma amp_diff (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) (hh : 0 < h) (hψ : ClassicalField d ψ) :
    DifferentiableAt ℝ (amplitude v d χ h ψ) y := by
  have hp := amount_pos hv hd hc hh hy
  have hq : ContDiffAt ℝ 2 (amplitude v d χ h ψ) y :=
    (compressed_reg hv hd hc hy hh hψ).div
      (((amount_reg hv hd hc hy h).sqrt hp.ne').of_le (by simp)) (Real.sqrt_pos.mpr hp).ne'
  exact hq.differentiableAt (by decide)

end Corner.SliceForm
