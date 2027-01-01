module
public import Resonant.NormalODE.FrameJet

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {N i j k l : ℕ} {d : Data N} {y : E N} {g : Field N}
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a : X} {b : Y} {u : X × Y → ℝ}


abbrev axes (I : Fin i → Fin N) := fun a => axis (I a)

lemma frame_proj (d : Data N) (g : Field N) (y : E N) (v : Fin i → E N) :
    frame d g i y (fun a => project d y (v a)) = frame d g i y v := by
  cases i with
  | zero => rfl
  | succ i => simp only [frame_succ,wt,pr_idem]

lemma frame_expand (d : Data N) (g : Field N) (y : E N) (v : Fin i → E N) :
    frame d g i y v = ∑ J, wt d v J y * frame d g i y (axes J) :=
  (frame_proj ..).symm.trans (expand_proj ..)

lemma first_slot (d : Data N) (g : Field N) (y w : E N) (v : Fin i → E N) :
    frame d g (i+1) y (Fin.cons w v) =
      ∑ b, w b * frame d g (i+1) y (Fin.cons (axis b) v) := by
  let h := (frame d g (i+1) y).curryLeft
  have he := congrArg (fun w => h w v) (decompose w)
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul] at he
  exact he.symm

/-- Recover ordinary differentiation along a tangent from the projected
derivative and the derivatives of all projection coefficients. -/
lemma frame_tangent (hn : ContDiffAt ℝ ∞ d.normal y) (hg : ContDiffAt ℝ ∞ g y)
    (v : Fin i → E N) {w : E N} (hw : project d y w = w) :
    fderiv ℝ (fun z => frame d g i z v) y w =
    (∑ J, fderiv ℝ (wt d v J) y w * frame d g i y (axes J)) +
      ∑ b, w b * frame d g (i+1) y (Fin.cons (axis b) v) := by
  rw [← first_slot,frame_succ]
  simp only [Fin.cons_succ,Fin.cons_zero,hw]
  let A := fun J z => frame d g i z (axes J)
  have hd J : DifferentiableAt ℝ (A J) y :=
    (frame_inf _ hn hg).differentiableAt (by simp)
  have hp J := (wt_smooth hn v J).differentiableAt (by simp)
  have he : (fun z => frame d g i z v) = fun z => ∑ J, wt d v J z * A J z :=
    funext fun _ => frame_expand ..
  rw [he,fderiv_fun_sum (A := fun J z => wt d v J z * A J z)
    (fun J _ => (hp J).mul (hd J)),sum_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [fderiv_fun_mul (hp J) (hd J),add_apply,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul,add_comm,mul_comm (A J y)]

end Corner.NormalODE
