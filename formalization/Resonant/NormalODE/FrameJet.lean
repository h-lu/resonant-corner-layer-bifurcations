module
public import Resonant.NormalODE.Tensor

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {N i j k l : ℕ} {d : Data N} {y : E N} {g : Field N}
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a : X} {b : Y} {u : X × Y → ℝ}


lemma in_fst (hu : DifferentiableAt ℝ u (a,b)) (e : X) :
    fderiv ℝ u (a,b) (e,0) = fderiv ℝ (fun x => u (x,b)) a e := by
  have h : HasFDerivAt (fun x => (x,b)) (ContinuousLinearMap.inl ℝ X Y) a :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  exact (DFunLike.congr_fun (hu.hasFDerivAt.comp a h).fderiv e).symm

lemma in_snd (hu : DifferentiableAt ℝ u (a,b)) (e : Y) :
    fderiv ℝ u (a,b) (0,e) = fderiv ℝ (fun x => u (a,x)) b e := by
  have h : HasFDerivAt (fun x => (a,x)) (ContinuousLinearMap.inr ℝ X Y) b :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  exact (DFunLike.congr_fun (hu.hasFDerivAt.comp b h).fderiv e).symm

lemma left_reg {m n : ℕ∞ω} (hu : ContDiffAt ℝ n u (a,b)) (hm : m+1 ≤ n) :
    ContDiffAt ℝ m (fun z : X × Y => fderiv ℝ (fun x => u (x,z.2)) z.1) (a,b) := by
  have h : ContDiffAt ℝ n
      (Function.uncurry (fun z : X × Y => fun x => u (x,z.2))) ((a,b),a) :=
    hu.comp (f := fun z : (X × Y) × X => (z.2,z.1.2)) _ (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  exact h.fderiv contDiffAt_fst hm

lemma mixed_symm (hu : ContDiffAt ℝ 2 u (a,b)) (e : X) (w : Y) :
    fderiv ℝ (fun c => fderiv ℝ (fun x => u (x,c)) a e) b w =
      fderiv ℝ (fun x => fderiv ℝ (fun c => u (x,c)) b w) a e := by
  let D := fun (v : X × Y) (z : X × Y) => fderiv ℝ u z v
  have hd (v) : DifferentiableAt ℝ (D v) (a,b) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)
  have hd' (v q) : fderiv ℝ (D v) (a,b) q = fderiv ℝ (fderiv ℝ u) (a,b) q v := by
    have h := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    unfold D
    rw [(h.hasFDerivAt.clm_apply (hasFDerivAt_const v (a,b))).fderiv]
    simp
  have he : (fun c => D (e,0) (a,c)) =ᶠ[𝓝 b]
      fun c => fderiv ℝ (fun x => u (x,c)) a e :=
    (continuousAt_const.prodMk_nhds continuousAt_id |>.eventually
      (hu.eventually (by simp))).mono fun _ h => in_fst (h.differentiableAt (by norm_num)) _
  have hw : (fun x => D (0,w) (x,b)) =ᶠ[𝓝 a]
      fun x => fderiv ℝ (fun c => u (x,c)) b w :=
    (continuousAt_id.prodMk_nhds continuousAt_const |>.eventually
      (hu.eventually (by simp))).mono fun _ h => in_snd (h.differentiableAt (by norm_num)) _
  rw [← he.fderiv_eq, ← hw.fderiv_eq, ← in_snd (hd _), ← in_fst (hd _),hd',hd']
  exact hu.isSymmSndFDerivAt (by simp) _ _

def entry (d : Data N) (v : Fin i → E N) (u : E N × X → ℝ) (z : E N × X) :=
  frame d (fun x => u (x,z.2)) i z.1 v

lemma entry_smooth {u : E N × X → ℝ} {r : ℕ∞ω} (v : Fin i → E N)
    (hn : ContDiffAt ℝ (r+i) d.normal y) (hu : ContDiffAt ℝ (r+i) u (y,a)) :
    ContDiffAt ℝ r (entry d v u) (y,a) := by
  induction i generalizing r with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at hu
    exact hu
  | succ i ih =>
    unfold entry; simp only [frame_succ]
    have hn' := hn.of_le (show r ≤ r+↑(i+1) from le_self_add)
    rw [Nat.cast_succ,add_comm (i:ℕ∞ω),← add_assoc] at hn hu
    apply ContDiffAt.sum
    intro J _
    refine ((wt_smooth hn' _ _).comp (f := Prod.fst) (y,a) contDiffAt_fst).mul ?_
    exact (left_reg (ih (fun t => axis (J t)) hn hu) le_rfl).clm_apply
      ((pr_smooth hn' _).comp (f := Prod.fst) (y,a) contDiffAt_fst)


/-- Differentiate the tensor with respect to an external parameter.
Only a finite jet is needed even when the input is smooth just at the trace. -/
lemma entry_diff {u : E N × X → ℝ} (v : Fin i → E N) (e : X)
    (hn : ContDiffAt ℝ (↑(i+1)) d.normal y) (hu : ContDiffAt ℝ (↑(i+1)) u (y,a)) :
    fderiv ℝ (fun c => entry d v u (y,c)) a e =
      entry d v (fun z => fderiv ℝ (fun c => u (z.1,c)) z.2 e) (y,a) := by
  induction i generalizing y with
  | zero => rfl
  | succ i ih =>
    let B := fun J : Fin i → Fin N => entry d (fun r => axis (J r)) u
    let P := fun J : Fin i → Fin N => wt d (fun r : Fin i => v r.succ) J y
    let w := project d y (v 0)
    have hB (J) : ContDiffAt ℝ 2 (B J) (y,a) := by
      have eq : (↑(i+1+1) : ℕ∞ω) = 2+i := by push_cast; ring
      rw [eq] at hn hu
      exact entry_smooth _ hn hu
    let L := fun (J : Fin i → Fin N) c => fderiv ℝ (fun z => B J (z,c)) y w
    have hd (J) : DifferentiableAt ℝ (L J) a := by
      have h := (left_reg (m := 1) (hB J) (by norm_num)).clm_apply
        (contDiffAt_const (c := w))
      exact (h.comp (f := fun c => (y,c)) a
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    unfold entry
    simp only [frame_succ]
    change fderiv ℝ (fun c => ∑ J, P J * L J c) a e = _
    rw [fderiv_fun_sum (A := fun J c => P J * L J c) (fun J _ => (hd J).const_mul _),sum_apply]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [fderiv_const_mul (hd J),smul_apply,smul_eq_mul]
    refine congrArg (P J * ·) ((mixed_symm (hB J) w e).trans ?_)
    apply DFunLike.congr_fun
    apply EventuallyEq.fderiv_eq
    filter_upwards [hn.eventually (by simp),
      (continuousAt_id.prodMk_nhds continuousAt_const).eventually
        (hu.eventually (by simp))] with z hz h
    exact ih _ (hz.of_le (by simp)) (h.of_le (by simp))


lemma entry_inf {u : E N × X → ℝ} (v : Fin i → E N)
    (hn : ContDiffAt ℝ ∞ d.normal y) (hu : ContDiffAt ℝ ∞ u (y,a)) :
    ContDiffAt ℝ ∞ (entry d v u) (y,a) :=
  by
    have h : (∞ + (i : ℕ∞ω)) = ∞ := by
      clear v
      induction i with
      | zero => simp
      | succ i ih => rw [Nat.cast_succ,← add_assoc,ih]; simp
    exact entry_smooth v (h.symm ▸ hn) (h.symm ▸ hu)

lemma frame_inf (v : Fin i → E N) (hn : ContDiffAt ℝ ∞ d.normal y)
    (hg : ContDiffAt ℝ ∞ g y) : ContDiffAt ℝ ∞ (fun x => frame d g i x v) y := by
  have h := entry_inf (a := (0:ℝ)) (u := fun z => g z.1) v hn
    (hg.comp (f := Prod.fst) (y,0) contDiffAt_fst)
  exact h.comp (f := fun x => (x,0)) y (contDiffAt_id.prodMk contDiffAt_const)

end Corner.NormalODE
