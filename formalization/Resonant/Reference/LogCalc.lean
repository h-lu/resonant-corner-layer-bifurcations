module
public import Resonant.Reference.Terminal

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {V U Y Z : Line} {s t a b c : ℝ} {i j k : ℕ}

lemma log_congr (he : U =ᶠ[𝓝 h] V) (i : ℕ) : logD i U h = logD i V h := by
  have ht : Tendsto (fun t => h * Real.exp t) (𝓝 (0:ℝ)) (𝓝 h) := by
    simpa using (show Continuous (fun t => h * Real.exp t) by fun_prop).tendsto 0
  exact Filter.EventuallyEq.iteratedDeriv_eq _ (he.comp_tendsto ht)

lemma path_diff (hf : ContDiffAt ℝ ∞ V h) (i : ℕ) :
    ContDiffAt ℝ i (fun t => V (h * Real.exp t)) 0 := by
  have he : ContDiffAt ℝ ∞ V (h * Real.exp 0) := by simpa
  exact (he.comp (f := fun t => h * Real.exp t) 0 (by fun_prop)).of_le (by simp)

lemma log_add (hu : ContDiffAt ℝ ∞ U h) (hv : ContDiffAt ℝ ∞ V h) (i : ℕ) :
    logD i (fun t => U t + V t) h = logD i U h + logD i V h :=
  iteratedDeriv_add (path_diff hu i) (path_diff hv i)

lemma log_sub (hu : ContDiffAt ℝ ∞ U h) (hv : ContDiffAt ℝ ∞ V h) (i : ℕ) :
    logD i (fun t => U t - V t) h = logD i U h - logD i V h :=
  iteratedDeriv_sub (path_diff hu i) (path_diff hv i)

lemma log_step (hh : 0 < h) (i : ℕ) (hu : ∀ t > 0, DifferentiableAt ℝ U t)
    (he : ∀ t > 0, t * deriv U t = V t) : logD (i+1) U h = logD i V h := by
  unfold logD
  rw [iteratedDeriv_succ']
  congr 2
  ext s
  have ht := mul_pos hh (Real.exp_pos s)
  exact ((hu _ ht).hasDerivAt.comp s ((Real.hasDerivAt_exp s).const_mul h)).deriv.trans
    ((mul_comm ..).trans (he _ ht))

def eMode (a c : ℝ) (V : Line) := fun h => eps h * c * V (a / eps h)

def evolve (V : Line) : Line := fun s => expo * (V s - s * deriv V s)

lemma Modes.evolve (h : Modes V) : Modes (RefBuild.evolve V) := by
  have hh : Modes (fun t => t * deriv V t) := by simpa using h.weighted 1
  exact Modes.scale expo (h.sub hh)

lemma Modes.eMode_diff (hv : Modes V) (hh : 0 < h) (a c : ℝ) :
    ContDiffAt ℝ ∞ (eMode a c V) h := by
  have he : ContDiffAt ℝ ∞ eps h := contDiffAt_id.rpow_const_of_ne hh.ne'
  exact (he.mul contDiffAt_const).mul
    (hv.reg.contDiffAt.comp (f := fun t => a / eps t) h
      (contDiffAt_const.div he (eps_pos hh).ne'))

lemma Modes.eMode_step (hv : Modes V) (hh : 0 < h) (a c : ℝ) :
    h * deriv (eMode a c V) h = eMode a c (RefBuild.evolve V) h := by
  have hd := Real.hasDerivAt_rpow_const (p := expo) (Or.inl hh.ne')
  have hu := (hasDerivAt_const h a).div hd (eps_pos hh).ne'
  have hf := (hd.mul_const c).mul ((hv.diff _).hasDerivAt.comp h hu)
  refine (congrArg (h * ·) hf.deriv).trans ?_
  simp only [Function.comp_apply,Pi.div_apply,eMode,eps,RefBuild.evolve,Real.rpow_sub hh,Real.rpow_one]
  have he := Real.rpow_pos_of_pos hh expo
  field_simp
  ring

lemma Modes.log_evolves (hV : Modes V) (i : ℕ) :
    ∃ U, Modes U ∧ ∀ a c h : ℝ, 0 < h → logD i (eMode a c V) h = eMode a c U h := by
  induction i generalizing V with
  | zero => exact ⟨V,hV,by simp [logD]⟩
  | succ i ih =>
    obtain ⟨U,hu,he⟩ := ih hV.evolve
    refine ⟨U,hu,fun a c h hh => ?_⟩
    exact (log_step hh i (fun _ ht => (hV.eMode_diff ht a c).differentiableAt (by simp))
      (fun _ ht => hV.eMode_step ht a c)).trans (he a c h hh)


lemma Modes.rate_error (hV : Modes V) {m D : ℝ} (hm : 0 < m) (hd : 0 < D) :
    ∃ C > 0, ∀ a b s e : ℝ, m ≤ a → m ≤ b → 0 ≤ s → 0 < e → |a-b| ≤ D*s →
      |V (a*s/e) - V (b*s/e)| ≤ C * e := by
  obtain ⟨B,hB,hv⟩ := (hV.weighted 2).bounded
  refine ⟨B * D / m^2,by positivity,fun a b s e ha hb hs he h => ?_⟩
  rcases hs.eq_or_lt with hs|hs
  · subst s
    simp only [mul_zero,zero_div,sub_self,abs_zero]
    positivity
  let t := s/e
  have ht : 0 < t := div_pos hs he
  have hm' := mul_pos hm ht
  have h1 : ∀ x ∈ Ici (m*t), ‖deriv V x‖ ≤ B / (m*t)^2 := by
    intro x hx
    have hx' : 0 < x := hm'.trans_le hx
    have h2 := hv x hx'.le
    rw [abs_mul,abs_of_pos (sq_pos_of_pos hx')] at h2
    rw [Real.norm_eq_abs,le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm'.le hx 2) (abs_nonneg _)).trans h2
  have hf := (convex_Ici (m*t)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hV.diff x) h1
    (show b*t ∈ Ici (m*t) from mul_le_mul_of_nonneg_right hb ht.le)
    (show a*t ∈ Ici (m*t) from mul_le_mul_of_nonneg_right ha ht.le)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_pos ht] at hf
  rw [mul_div_assoc,mul_div_assoc b]
  refine hf.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h ht.le) (by positivity)).trans ?_)
  unfold t
  field_simp
  linarith

end Corner.RefBuild
