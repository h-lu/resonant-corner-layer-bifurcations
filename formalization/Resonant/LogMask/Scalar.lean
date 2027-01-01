module
public import Resonant.LogTail.Mode
public import Resonant.Reference.Gate

@[expose] public noncomputable section
namespace Corner.LogMask
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster Away Isolate Locality
variable {N k n m : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {x y : E N}
    {f g u w φ : Field N} {U : Family N} {v : Normal} {β : Weight B}
    {a b c h r t s A C K L ε : ℝ} {ι : Type} {R : Regime ι}
    {Y : ι → Field N} {V : ι → X B} {ℓ : ι → ℝ}
open LogTail Outside
variable {χ : Line} {T : Collar d} {G : ι → Field N} {W : ι → X B} {δ : ι → ℝ}

def apply (χ : Line) (t : ℝ) (f : Field N) : Field N := χ ∘ (t • f)

lemma smooth (hχ : ContDiff ℝ ∞ χ) (hf : Smooth d.closed f) (t : ℝ) :
    Smooth d.closed (apply χ t f) :=
  fun x hx => hχ.contDiffAt.comp x (contDiffAt_const.smul (hf x hx))

lemma derivative (hχ : ContDiff ℝ ∞ χ) (hf : ContDiffAt ℝ ∞ f x) (t : ℝ) (j : Fin N) :
    dir (apply χ t f) j x = apply (deriv χ) t f x * (t * dir f j x) := by
  have hh := ((hχ.differentiable (by simp) ((t • f) x)).hasDerivAt.comp_hasFDerivAt x
    ((hf.differentiableAt (by simp)).hasFDerivAt.const_smul t)).fderiv
  simp only [dir,Flatten.D,apply]
  rw [hh]
  simp

lemma bounded (hχ : ContDiff ℝ ∞ χ) (ht : tsupport χ ⊆ Icc (-1) 1) :
    ∃ C > 0, ∀ t, ‖χ t‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hχ.continuous.continuousOn
  refine ⟨|C|+1,by positivity,fun t => ?_⟩
  by_cases hn : χ t = 0
  · rw [hn,norm_zero]; positivity
  exact (hC t (ht (subset_tsupport χ hn))).trans (by linarith [le_abs_self C])

lemma jets (hχ : ContDiff ℝ ∞ χ) (ht : tsupport χ ⊆ Icc (-1) 1) (hf : Smooth B.d.closed f)
    (hd : Cost R false δ) (n : ℕ) :
    Jets R false n (fun i => Away.trace B (apply χ (δ i) f)) := by
  have hc (χ : Line) (hχ : ContDiff ℝ ∞ χ) (ht : tsupport χ ⊆ Icc (-1) 1) :
      Cost R false (fun i => Away.trace B (apply χ (δ i) f)) := by
    obtain ⟨C,hC,hb⟩ := bounded hχ ht
    apply Cost.of_le (Rate.const R hC.le)
    refine Eventually.of_forall fun i => (ContinuousMap.norm_le _ hC.le).mpr fun x => ?_
    rw [← trace_eq B (smooth hχ hf (δ i))]
    exact hb _
  induction n generalizing χ with
  | zero => exact hc _ hχ ht
  | succ n ih =>
    refine ⟨hc _ hχ ht,fun j i => Away.trace B (dir (apply χ (δ i) f) j),
      Eventually.of_forall fun i => trace_grad (smooth hχ hf _) (trace_eq B (smooth hχ hf _)),?_⟩
    intro j
    have hs := (hχ.of_le (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).deriv'
    have hl := ih hs (tsupport_deriv_subset.trans ht)
    have hr := (Jets.smooth (B := B) R n (dir_smooth hf j)).smul hd
    refine (hl.mul hr).congr (Eventually.of_forall fun i => ?_)
    ext x
    rw [ContinuousMap.mul_apply,ContinuousMap.smul_apply,
      ← trace_eq B (dir_smooth (smooth hχ hf _) j),← trace_eq B (smooth hs hf _)]
    exact derivative hχ (hf _ x.2) _ _

end Corner.LogMask
