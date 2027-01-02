module
public import Resonant.Reference.TraceCoeff
public import Resonant.Reference.Intrinsic
public import Resonant.NormalODE.Tensor

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y e : E N} {r h s t σ a b : ℝ} {i j k l n : ℕ}
variable {m : Mode} {F G : TraceFn N} {w u : ℝ → Line} {o : Letter N} {z : Coord N}

open NormalODE

def sectionAt (F : TraceFn N) (h s : ℝ) : Field N := fun y => F (h,y,s)

def projT (d : Data N) (F : TraceFn N) (e : E N) (z : Coord N) :=
  fderiv ℝ (sectionAt F z.1 z.2.2) z.2.1 (project d z.2.1 e)

lemma section_diff (hf : DifferentiableAt ℝ F z) (e : E N) (m : Mode) :
    fderiv ℝ (sectionAt F z.1 z.2.2) z.2.1 e = stepD m (.base e) F z := by
  have hh := (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2.1).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) z.2.1).prodMk (hasFDerivAt_const z.2.2 _))
  exact DFunLike.congr_fun (hf.hasFDerivAt.comp _ hh).fderiv e

lemma Run.proj (hf : Run d m w (n+1) F) (hd : Geometry d) (e : E N) :
    Run d m w n (projT d F e) := by
  let P := fun (i : Fin N) y => project d y e i
  have hp (i) : Smooth d.surface (P i) :=
    fun x hx => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x
      (pr_smooth (Zoom.normal_inf hd hx) e)
  have hh := run_sum (S := Finset.univ) fun i _ =>
    (run_base hd (hp i) m n).unit_mul (hf.step (.base (NormalODE.axis i)))
  refine hh.congr ?_
  filter_upwards [hf.reg] with h hr y hy s hs
  filter_upwards [((hr _ hy _ hs).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)]
    with z hz
  rw [projT]
  conv_rhs => arg 2; rw [← decompose (project d z.2.1 e)]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.mul_apply,smul_eq_mul]
  simp only [section_diff (hz.differentiableAt one_ne_zero) _ m]
  rfl

def faceT (d : Data N) (F : TraceFn N) (v : Fin j → E N) (z : Coord N) :=
  frame d (sectionAt F z.1 z.2.2) j z.2.1 v

lemma Run.face (hf : Run d m w (n+j) F) (hd : Geometry d) (v : Fin j → E N) :
    Run d m w n (faceT d F v) := by
  induction j generalizing n with
  | zero => exact hf
  | succ j ih =>
    rw [show n+(j+1) = n+1+j by omega] at hf
    let B := fun (I : Fin j → Fin N) => wt d (fun a : Fin j => v a.succ) I
    have hb (I) : Smooth d.surface (B I) := fun _ hx => wt_smooth (Zoom.normal_inf hd hx) _ _
    let A := fun I : Fin j → Fin N => faceT d F (fun a => NormalODE.axis (I a))
    have ha (I) : Run d m w (n+1) (A I) := ih hf _
    have ht := run_sum (S := Finset.univ) fun I _ =>
      (run_base hd (hb I) m n).unit_mul ((ha I).proj hd (v 0))
    refine ht.congr (Eventually.of_forall fun _ _ _ _ _ => Eventually.of_forall fun z => ?_)
    rw [faceT,frame_succ]
    simp only [Finset.sum_apply,Pi.mul_apply]
    rfl

lemma section_smooth (hf : ContDiffAt ℝ ∞ F (h,y,s)) :
    ContDiffAt ℝ ∞ (sectionAt F h s) y :=
  hf.comp (f := fun x => (h,x,s)) y
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))

lemma Run.norm (hf : Run d m w j F) (hd : Geometry d) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s, valid d m h s → ∀ y ∈ d.surface,
      covNorm d (sectionAt F h s) j y ≤ C * |w h s| := by
  have hh : Run d m w (0+j) F := by simpa
  choose C _ hc using fun I : Fin j → Fin N =>
    (hh.face hd (fun a => NormalODE.axis (I a))).size
  let r := ∑ I, C I ^ 2
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨Real.sqrt r + 1,by positivity,?_⟩
  filter_upwards [hf.reg,eventually_all.mpr hc] with h hs hb s hv y hy
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (abs_nonneg (w h s)))
  rw [covNorm,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt hr]
  unfold r
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [← mul_pow,frame_cov _ ((Zoom.normal_inf hd hy).of_le (by simp))
    ((section_smooth (hs _ hy _ hv)).of_le (by simp))]
  exact sq_le_sq.mpr ((hb I y hy s hv).trans (le_abs_self _))

end Corner.RefBuild
