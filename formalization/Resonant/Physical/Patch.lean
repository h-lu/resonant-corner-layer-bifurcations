module
public import Resonant.Physical.Switch

/-! Assemble local boundary cutoffs. The estimate is only needed in the
one direction ∇u. No constant for the full derivatives is asserted. -/
@[expose] public noncomputable section
namespace Corner.Physical
open MeasureTheory Filter Set Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {u f b : Field N} {x v : E N} {F G : ℕ → Field N}

def CutFamily (d : Data N) (u : Field N) (F : ℕ → Field N) : Prop :=
  (∀ n, ContDiff ℝ 1 (F n)) ∧
  (∀ n x, F n x ∈ Icc (0:ℝ) 1) ∧
  (∀ x ∈ d.Ω, ∀ᶠ n in atTop, F n =ᶠ[𝓝 x] 1) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ x ∈ d.Ω, |fderiv ℝ (F n) x (gradient u x)| ≤ C

lemma CutFamily.one (d : Data N) (u : Field N) : CutFamily d u 1 :=
  ⟨fun _ => contDiff_const,fun _ _ => ⟨zero_le_one,le_rfl⟩,
    fun _ _ => Eventually.of_forall fun _ => EventuallyEq.rfl,
    0,le_rfl,fun n x _ => by simp⟩

lemma CutFamily.mul (hF : CutFamily d u F) (hG : CutFamily d u G) : CutFamily d u (F * G) := by
  refine ⟨fun n => (hF.1 n).mul (hG.1 n),fun n x => ?_,fun x hx => ?_,?_⟩
  · obtain ⟨a,b⟩ := hF.2.1 n x
    obtain ⟨c,e⟩ := hG.2.1 n x
    exact ⟨mul_nonneg a c,(mul_le_mul_of_nonneg_right b c).trans ((one_mul _).le.trans e)⟩
  · filter_upwards [hF.2.2.1 x hx,hG.2.2.1 x hx] with n hn hn'
    rw [Pi.mul_apply]
    simpa only [one_mul] using hn.mul hn'
  · obtain ⟨C,hC,h⟩ := hF.2.2.2
    obtain ⟨D,hD,h'⟩ := hG.2.2.2
    refine ⟨C+D,add_nonneg hC hD,fun n x hx => ?_⟩
    have h₁ := ((hF.1 n).differentiable (by decide) x).hasFDerivAt
    have h₂ := ((hG.1 n).differentiable (by decide) x).hasFDerivAt
    obtain ⟨a,b⟩ := hF.2.1 n x
    obtain ⟨c,e⟩ := hG.2.1 n x
    rw [Pi.mul_apply,(h₁.mul h₂).fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul]
    apply le_trans (abs_add_le _ _)
    simp only [abs_mul,abs_of_nonneg a,abs_of_nonneg c]
    nlinarith [h n x hx,h' n x hx,abs_nonneg (fderiv ℝ (F n) x (gradient u x)),
      abs_nonneg (fderiv ℝ (G n) x (gradient u x))]

lemma blend_outside (h : x ∉ tsupport b) (f : Field N) (n : ℕ) :
    blend b f n =ᶠ[𝓝 x] 1 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
  simp [blend,hy]

lemma patch (hd : Geometry d) (hu : ClassicalField d u) (hx : x ∈ frontier d.Ω) :
    ∃ F : ℕ → Field N, CutFamily d u F ∧
      ∀ᶠ y in 𝓝 x, y ∈ frontier d.Ω → ∀ n, F n =ᶠ[𝓝 y] 0 := by
  obtain ⟨_,f,hf,hz,hn,hs,_⟩ := hd.domain.2.2.2 x hx
  have hf' : ContDiffAt ℝ 2 f x := hf.of_le (by simp)
  obtain ⟨C,hC,h⟩ := normal_bound hd hu hx hf' hz hn hs
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (((hf'.eventually (by decide)).and hs.eventually_nhds).and h)
  let b : ContDiffBump x := ⟨r/4,r/2,by linarith,by linarith⟩
  have hb : ContDiff ℝ 1 (b : Field N) := b.contDiff
  have hs' : tsupport (b : Field N) ⊆ ball x r := by
    rw [b.tsupport_eq]
    exact closedBall_subset_ball (show r/2 < r by linarith)
  have hf₁ (z) (hz : z ∈ tsupport (b : Field N)) : ContDiffAt ℝ 1 f z :=
    (hsub (hs' hz)).1.1.of_le (by decide)
  refine ⟨blend b f,⟨fun n => ?_,fun n y => ?_,fun y hy => ?_,?_⟩,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport (b : Field N)
    · exact contDiffAt_const.sub (hb.contDiffAt.mul (contDiffAt_const.sub
        (step_diff (hf₁ y hy) n)))
    · exact contDiffAt_const.congr_of_eventuallyEq (blend_outside hy f n)
  · have h₁ : 0 ≤ step f n y := Real.smoothTransition.nonneg _
    have h₂ : step f n y ≤ 1 := Real.smoothTransition.le_one _
    have h₃ : 0 ≤ b y := b.nonneg
    have h₄ : b y ≤ 1 := b.le_one
    simp only [blend,mem_Icc]
    constructor <;> nlinarith
  · by_cases hm : y ∈ tsupport (b : Field N)
    · have hl := (hsub (hs' hm)).1.2.self_of_nhds.mp hy
      filter_upwards [step_one (hf₁ y hm).continuousAt hl] with n hn
      filter_upwards [hn] with z he
      simp [blend,he]
    · exact Eventually.of_forall (blend_outside hm f)
  · obtain ⟨B,hB,hb'⟩ := transition_bound
    have hg : ContinuousOn (gradient u) d.closed :=
      grad_cont (fun z hz => (hu.1 z hz).of_le (by decide))
    obtain ⟨D,hD⟩ := hd.compact.exists_bound_of_continuousOn
      ((hb.continuous_fderiv (by decide)).continuousOn.clm_apply hg)
    refine ⟨|D|+B*C,by positivity,fun n y hy => ?_⟩
    by_cases hm : y ∈ tsupport (b : Field N)
    · exact blend_bound (hf₁ y hm) hb.contDiffAt ⟨b.nonneg,b.le_one⟩
        ((hD y (subset_closure hy)).trans (le_abs_self _)) _
        (step_bound (hf₁ y hm) hb' hC (hsub (hs' hm)).2 _)
    · rw [(blend_outside hm f n).fderiv_eq]
      simp
      positivity
  · filter_upwards [ball_mem_nhds x hr,b.eventuallyEq_one.eventuallyEq_nhds] with y hy he hy' n
    have hd' := (hsub hy).1.1.continuousAt
    have hs'' := (hsub hy).1.2
    have hzero : f y = 0 := by
      refine le_antisymm ?_ (not_lt.mp (mt hs''.self_of_nhds.mpr (hd.isOpen.frontier_eq ▸ hy').2))
      by_contra! hpos
      have hne : ∀ᶠ z in 𝓝 y, z ∉ d.Ω := by
        filter_upwards [hs'',hd'.eventually (lt_mem_nhds hpos)] with z hz h
        exact mt hz.mp (not_lt.mpr (le_of_lt h))
      exact (mem_closure_iff_frequently.mp (frontier_subset_closure hy')) hne
    filter_upwards [he,step_zero hd' hzero n] with z h₁ h₂
    simp [blend,h₁,h₂]

end Corner.Physical
