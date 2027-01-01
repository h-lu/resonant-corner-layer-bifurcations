module
public import Resonant.Reference.Gate

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {A B : Line} {a b c : ℝ} {γ δ : Field N} {W : Coeff N} {l : ℕ}
variable {L : ℝ} {f g : Family N}
open Outside Physical
variable {η χ : Line} {T : Collar d} {z n' : E N}

lemma grad_mul (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
    gradient (p*q) x = p x • gradient q x + q x • gradient p x := by
  apply ext_inner_right ℝ
  intro u
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_gradient_left,
    inner_gradient_left,inner_gradient_left]
  exact DFunLike.congr_fun (hp.hasFDerivAt.mul hq.hasFDerivAt).fderiv u

def localDefect (p q : Field N) (x : E N) :=
  2 * ⟪gradient p x,gradient q x⟫ + q x / p x * ‖gradient p x‖^2

lemma speed_mul (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x)
    (hn : p x ≠ 0) (hu : speedSq q x = 1) :
    speedSq (p*q) x = p x^2 + localDefect p q x * (p*q) x := by
  rw [speed_grad] at hu
  rw [speed_grad,grad_mul hp hq,← real_inner_self_eq_norm_sq,inner_add_left,
    inner_add_right,inner_add_right]
  simp only [real_inner_smul_left,real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq,hu,
    real_inner_comm (gradient q x) (gradient p x),localDefect,Pi.mul_apply]
  field_simp
  ring

lemma defect_reg (hp : ContDiffAt ℝ ∞ p x) (hq : ContDiffAt ℝ ∞ q x) (hn : p x ≠ 0) :
    ContDiffAt ℝ ∞ (localDefect p q) x := by
  have hi := hp.gradient_right (m := ∞) (by simp)
  have hj := hq.gradient_right (m := ∞) (by simp)
  exact (contDiffAt_const.mul (hi.inner ℝ hj)).add ((hq.div hp hn).mul (hi.norm_sq ℝ))

lemma speed_smooth (hp : ContDiffAt ℝ ∞ p x) : ContDiffAt ℝ ∞ (speedSq p) x := by
  rw [show speedSq p = fun y => ‖gradient p y‖^2 by ext; exact speed_grad ..]
  exact (hp.gradient_right (m := ∞) (by simp)).norm_sq ℝ

def defect (d : Data N) (η : Line) (x : E N) :=
  if phase d η x = 0 then localDefect (rate d) (depth d) x
  else (speedSq (phase d η) x - (rate d x)^2) / phase d η x

lemma Wall.eikonal (hw : Wall d a) (hd : Geometry d) (hη : Gate η b c)
    (hb : b < a) (hx : bdryDist d x < b)
    (hg : DifferentiableAt ℝ (rate d) x) (hn : rate d x ≠ 0) :
    speedSq (phase d η) x = rate d x ^ 2 +
      localDefect (rate d) (depth d) x * phase d η x := by
  have hh := hx.trans hb
  have he := phase_eq hd hη hx
  have hr : ContDiffAt ℝ ∞ (depth d) x := (hw.regular hd hh).1.snd
  rw [he.eq_of_nhds,speed_grad,he.gradient_eq,← speed_grad]
  exact speed_mul hg (hr.differentiableAt (by simp)) hn (hw.unit hd hh)

lemma Wall.defect_near (hw : Wall d a) (hd : Geometry d) (hη : Gate η b c)
    (hb : b < a) (hx : bdryDist d x < b) (hz : x ∈ off d) :
    defect d η =ᶠ[𝓝 x] localDefect (rate d) (depth d) := by
  have ht := (rate_pos hd).1 x hz
  filter_upwards [((continuous_infDist_pt (frontier d.Ω)).continuousAt.eventually (gt_mem_nhds hx)),
    (ht.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp),
    ht.continuousAt.eventually_ne ((rate_pos hd).2 _ hz).ne'] with y hy hf hn
  rw [defect]
  split_ifs with h
  · rfl
  rw [hw.eikonal hd hη hb hy (hf.differentiableAt (by simp)) hn,add_sub_cancel_left,
    mul_div_cancel_right₀ _ h]

lemma Wall.make_phase (hw : Wall d a) (hd : Geometry d) (hη : Gate η b c)
    (hb : 0 < b) (hc : c < a) : Phase d (rate d) (phase d η) (defect d η) := by
  have hr := hw.phase_regular hd hη hc
  have h1 := hη.tight.trans hc
  refine ⟨rate_pos hd,hr,?_,?_,fun _ _ => rate_sq ..,?_⟩
  · intro x hx
    rcases closed_cases hd hx.1 with hi|hi
    · have hn := (hw.phase_pos hd hη hc hx hi).ne'
      refine (((speed_smooth (hr x hx)).sub (((rate_pos hd).1 _ hx).pow 2)).div
        (hr _ hx) hn).congr_of_eventuallyEq ?_
      filter_upwards [(hr _ hx).continuousAt.eventually_ne hn] with y hy
      exact ite_eq_right hy
    have hz : bdryDist d x = 0 := infDist_zero_of_mem hi
    exact (defect_reg ((rate_pos hd).1 _ hx) (show ContDiffAt ℝ ∞ (depth d) x from
      (hw.regular hd (hz.trans_lt hw.pos)).1.snd) ((rate_pos hd).2 _ hx).ne').congr_of_eventuallyEq
        (hw.defect_near hd hη h1 (hz.trans_lt hb) hx)
  · intro x hx
    rcases closed_cases hd hx.1 with hi|hi
    · exact (hw.phase_pos hd hη hc hx hi).le
    exact (phase_wall hd hη hb hi).ge
  intro x hx
  rcases closed_cases hd hx.1 with hi|hi
  · have hn := (hw.phase_pos hd hη hc hx hi).ne'
    rw [defect,ite_eq_right hn,div_mul_cancel₀ _ hn,add_sub_cancel]
  have hz : bdryDist d x = 0 := infDist_zero_of_mem hi
  rw [(hw.defect_near hd hη h1 (hz.trans_lt hb) hx).eq_of_nhds]
  exact hw.eikonal hd hη h1 (hz.trans_lt hb) (((rate_pos hd).1 _ hx).differentiableAt
    (by simp)) ((rate_pos hd).2 _ hx).ne'


lemma Wall.phase_gradient (hw : Wall d a) (hd : Geometry d)
    (hη : Gate η b c) (hb : 0 < b) (hx : x ∈ frontier d.Ω) (hn : Outward d.Ω x n') :
    gradient (phase d η) x = -(rate d x) • n' := by
  have hz : bdryDist d x = 0 := infDist_zero_of_mem hx
  have hu := coords_base hd hx
  obtain ⟨hi,hg⟩ := hw.regular hd (hz.trans_lt hw.pos)
  have hr : ContDiffAt ℝ ∞ (depth d) x := hi.snd
  rw [(phase_eq hd hη (hz.trans_lt hb)).gradient_eq,grad_mul
    (((rate_pos hd).1 _ (wall_off hd hx)).differentiableAt (by simp))
    (hr.differentiableAt (by simp)),hg,show foot d x = x from congrArg Prod.fst hu,
    show depth d x = 0 from congrArg Prod.snd hu,inward_eq hd hx hn,zero_smul,
    add_zero,neg_smul,smul_neg]

end Corner.RefBuild
