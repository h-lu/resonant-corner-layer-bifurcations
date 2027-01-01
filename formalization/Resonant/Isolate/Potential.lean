module
public import Resonant.Isolate.Drift
public import Resonant.Isolate.Trace
public import Resonant.Reference.LogOne

@[expose] public noncomputable section
namespace Corner.Isolate
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing
variable {B : Base N} {f g φ ψ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}
open Away
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {z z' f₀ g₀ : ι → X B} {α β : ι → ℝ}

lemma time_deriv (h t : ℝ) : HasDerivAt (timeH h) (timeH h t) t :=
  (Real.hasDerivAt_exp t).const_mul h

lemma time_smooth (h : ℝ) : ContDiff ℝ ∞ (timeH h) := by
  unfold timeH
  fun_prop

lemma log_pot (ht : At B U h) (hx : x ∈ B.d.closed) :
    h * changeH (scalarPot B.d U) h x =
      (logD 1 (fun t => Z B.d U t x) h - 2 * Z B.d U h x) / h^2 := by
  have hh := ht.pos
  have hu : DifferentiableAt ℝ (fun t => U t x) h :=
    ((ht.smooth x hx).comp (f := fun t => (t,x)) h
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hz : DifferentiableAt ℝ (fun t => Z B.d U t x) h :=
    ((hu.sub_const _).const_mul _).div differentiableAt_id hh.ne'
  have hd := changeH_deriv ((ht.scalar_reg hx).differentiableAt one_ne_zero)
  have he := hd.unique (hz.hasDerivAt.div ((hasDerivAt_id' h).pow 2)
    (pow_ne_zero _ hh.ne'))
  rw [he,RefBuild.log_one hz]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  field_simp

lemma drift_bound (hs : Interval B U ε) (hε : 0 < ε) (hw : Weights B.d U) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      ‖h • deriv (potential B U) h‖ ≤ 2*C*(1+‖gap B‖/h)/h^2 := by
  obtain ⟨_,_,C,hc,he⟩ := hw
  refine ⟨C,hc,?_⟩
  filter_upwards [he,Ioo_mem_nhdsGT hε] with h h₀ hh
  have hp : 0 < h := hh.1
  have ht : h ∈ Ioo 0 ε := hh
  obtain ⟨p,hp',hp''⟩ := hs.derivative ht
  rw [hp'.hasDerivAt.deriv,ContinuousMap.norm_le _ (by positivity)]
  intro x
  rw [ContinuousMap.smul_apply,smul_eq_mul,← hp'' x,Real.norm_eq_abs,
    log_pot (hs _ ht) x.2,abs_div,abs_of_pos (sq_pos_of_pos hp)]
  refine div_le_div_of_nonneg_right ((abs_sub ..).trans ?_) (sq_nonneg _)
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hq : |B.d.q x| ≤ ‖gap B‖ :=
    (Real.norm_eq_abs _).symm.le.trans ((gap B).norm_coe_le_norm x)
  have hz := h₀ x x.2
  unfold weight at hz
  have hk := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq hp.le) hc.le
  linarith only [hz,hk,abs_nonneg (logD 1 (fun t => Z B.d U t x) h)]



lemma inv (R : Regime ι) : Cost R false (fun i => (R.h i)⁻¹) := by
  exact (Cost.power R (-1)).congr (R.pos.mono fun _ hi => by simp only [Real.rpow_neg hi.le,Real.rpow_one])

lemma inv_sq (R : Regime ι) : Cost R false (fun i => (R.h i ^ 2)⁻¹) := by
  simpa only [← sq,inv_pow] using (inv R).mul (inv R)

lemma mul_time (R : Regime ι) : Cost R false (fun i => (R.h i) ^ 2) := by
  simpa only [← sq] using (Cost.h R).mul (Cost.h R)

lemma potential_cost (hs : Interval B U ε) (he : 0 < ε) (hw : Weights B.d U)
    (R : Regime ι) :
    Cost R false (fun i => R.h i • deriv (potential B U) (R.h i)) := by
  obtain ⟨C,_,hc⟩ := drift_bound hs he hw
  have hh := (Cost.const R (2*C)).mul ((Cost.const R (1:ℝ)).add ((Cost.const R ‖gap B‖).mul
    (inv R)))
  refine Cost.of_le (hh.mul (inv_sq R)) ?_
  filter_upwards [R.down.eventually hc] with i hi
  simp only [div_eq_mul_inv] at hi
  exact hi.trans (le_abs_self _)

lemma potential_flat (hs : Interval B U ε) (he : 0 < ε) (hw : Weights B.d U)
    (ht : Cost R true τ) :
    Cost R true (fun i => potential B U (timeH (R.h i) (τ i)) - potential B U (R.h i)) := by
  have hb (σ) (hσ : Cost R true σ) : ∀ᶠ i in R.l, timeH (R.h i) (σ i) ∈ Ioo 0 ε :=
    (time_down (flat_zero hσ)).eventually (Ioo_mem_nhdsGT he)
  let F := fun i => potential B U ∘ timeH (R.h i)
  have hz (i) : F i 0 = potential B U (R.h i) := by simp [F,timeH]
  simp_rw [← hz]
  apply flat_drift (f := F) ht
  · intro σ hσ
    filter_upwards [hb σ hσ] with i hi
    exact (potential_smooth hs hi).comp _ (time_smooth _).contDiffAt
  intro σ hσ
  apply (from_move (flat_zero hσ) (potential_cost hs he hw (move (flat_zero hσ)))).congr
  filter_upwards [hb σ hσ] with i hi
  exact (((potential_smooth hs hi).differentiableAt (by simp)).hasDerivAt.scomp
    (σ i) (time_deriv (R.h i) _)).deriv

end Corner.Isolate
