module
public import Resonant.NormalODE.TangentFrame
public import Resonant.NormalODE.Jet

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {N i j k l : ℕ} {d : Data N} {y : E N} {g : Field N}
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a : X} {b : Y} {s : ℝ}
    {F : E N × X → Line} {G : X → Line}


def pj (F : E N × X → Line) (v : Fin l → X) (z : E N × X) (s : ℝ) :=
  iteratedFDeriv ℝ l (fun x => F (z.1,x) s) z.2 v

lemma pj_zero (F : E N × X → Line) (v : Fin 0 → X) : pj F v = F := by
  ext
  exact iteratedFDeriv_zero_apply _

lemma pj_cons (v : Fin l → X) (e : X)
    (h : ContDiffAt ℝ (↑(l+1)) (Function.uncurry F) ((y,a),s)) :
    pj F (Fin.cons e v) (y,a) s =
      fderiv ℝ (fun x => pj F v (y,x) s) a e := by
  have hu : ContDiffAt ℝ (↑(l+1)) (fun x => F (y,x) s) a :=
    h.comp (f := fun x => ((y,x),s)) a
      ((contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const)
  have hd := hu.differentiableAt_iteratedFDeriv (m := l) (by exact_mod_cast Nat.lt_succ_self l)
  have he := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l => X) ℝ v).comp_hasFDerivAt
    hd.hasFDerivAt
  unfold pj
  rw [iteratedFDeriv_succ_apply_left,Fin.cons_zero,Fin.tail_cons]
  exact (DFunLike.congr_fun he.fderiv e).symm

lemma pj_reg {r : ℕ∞ω} (v : Fin l → X)
    (h : ContDiffAt ℝ (r+l) (Function.uncurry F) ((y,a),s)) :
    ContDiffAt ℝ r (Function.uncurry (pj F v)) ((y,a),s) := by
  induction l generalizing r with
  | zero => rw [pj_zero]; simpa using h
  | succ l ih =>
    have h' := h.of_le (show (↑(l+1) : ℕ∞ω) ≤ r+↑(l+1) from le_add_self)
    rw [Nat.cast_succ,add_comm (l:ℕ∞ω),← add_assoc] at h
    have hv := ih (Fin.tail v) h
    have ht : ContDiffAt ℝ (r+1) (Function.uncurry
        (fun z : (E N × X) × ℝ => fun x => pj F (Fin.tail v) (z.1.1,x) z.2))
        (((y,a),s),a) :=
      hv.comp (f := fun z : ((E N × X) × ℝ) × X => ((z.1.1.1,z.2),z.1.2)) (((y,a),s),a)
        ((contDiffAt_fst.fst.fst.prodMk contDiffAt_snd).prodMk contDiffAt_fst.snd)
    refine ((ht.fderiv (g := fun z => z.1.2) contDiffAt_fst.snd le_rfl).clm_apply
      (contDiffAt_const (c := v 0))).congr_of_eventuallyEq ?_
    filter_upwards [h'.eventually (by simp)] with z hz
    exact (congrArg (fun w => pj F w z.1 z.2) (Fin.cons_self_tail v).symm).trans
      (pj_cons _ _ hz)

lemma Reg.pj {O : Set (E N × X)} (h : Reg O F) (v : Fin l → X) : Reg O (pj F v) := by
  have h' : (∞ + (l : ℕ∞ω)) = ∞ := by
    clear v
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.cast_succ,← add_assoc,ih]; simp
  exact fun _ hz t => pj_reg v (by rw [h']; exact h _ hz t)


lemma rd_reg (j k : ℕ)
    (h : ContDiffAt ℝ (↑(j+k)) (Function.uncurry G) (a,s)) :
    ContDiffAt ℝ (↑k) (Function.uncurry (rd G j)) (a,s) := by
  induction j generalizing k with
  | zero => rw [rd_zero]; simpa using h
  | succ j ih =>
    rw [show j+1+k = j+(k+1) by omega] at h
    have ht : ContDiffAt ℝ (↑(k+1)) (Function.uncurry (fun z : X × ℝ => rd G j z.1))
        ((a,s),s) := (ih _ h).comp (f := fun z : (X × ℝ) × ℝ => (z.1.1,z.2))
          ((a,s),s) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    rw [rd_succ]
    exact (ht.fderiv (g := Prod.snd) contDiffAt_snd (by simp)).clm_apply contDiffAt_const

lemma pd_rd_finite (e : X) (h : ContDiffAt ℝ (↑(j+1)) (Function.uncurry G) (a,s)) :
    pd (rd G j) e a s = rd (pd G e) j a s := by
  induction j generalizing s with
  | zero => rw [rd_zero,rd_zero]
  | succ j ih =>
    have he : pd (rd G j) e a =ᶠ[𝓝 s] rd (pd G e) j a := by
      filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually
        (h.eventually (by simp))] with t ht
      exact ih (ht.of_le (by simp))
    simp only [rd_succ]
    rw [← he.deriv_eq]
    have ht : ContDiffAt ℝ 2 (Function.uncurry (rd G j)) (a,s) := by
      simpa using rd_reg j 2 h
    exact (mixed_symm ht e 1).symm

lemma pj_rd_cons (v : Fin l → X) (e : X)
    (h : ContDiffAt ℝ (↑(j+1+l)) (Function.uncurry F) ((y,a),s)) :
    fderiv ℝ (fun x => rd (pj F v) j (y,x) s) a e =
      rd (pj F (Fin.cons e v)) j (y,a) s := by
  have ht : ContDiffAt ℝ (↑(j+1)) (Function.uncurry (pj F v)) ((y,a),s) :=
    pj_reg v (by rw [← Nat.cast_add]; exact h)
  let G := fun x => pj F v (y,x)
  have hG : ContDiffAt ℝ (↑(j+1)) (Function.uncurry G) (a,s) :=
    ht.comp (f := fun z : X × ℝ => ((y,z.1),z.2)) (a,s)
      ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)
  refine (pd_rd_finite e hG).trans ?_
  have he : pd G e a =ᶠ[𝓝 s] pj F (Fin.cons e v) (y,a) := by
    filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually
      (h.eventually (show (↑(j+1+l) : ℕ∞ω) ≠ ∞ from by generalize j+1+l = n; simp))] with t ht
    exact (pj_cons v e (ht.of_le (by exact_mod_cast (by omega : l+1 ≤ j+1+l)))).symm
  exact he.iteratedDeriv_eq _

end Corner.NormalODE
