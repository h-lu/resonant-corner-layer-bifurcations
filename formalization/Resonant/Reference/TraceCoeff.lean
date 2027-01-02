module
public import Resonant.Reference.TraceAlgebra
public import Resonant.Reference.Panel

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y e : E N} {r h s t σ a b : ℝ} {i j k l n : ℕ}
variable {m : Mode} {F G : TraceFn N} {w u : ℝ → Line} {o : Letter N} {z : Coord N}

lemma Run.unit_mul (ha : Run d m 1 n G) (hf : Run d m w n F) :
    Run d m w n (G*F) := by simpa only [one_mul] using ha.mul hf

lemma run_zero (d : Data N) (m : Mode) (w : ℝ → Line) (n : ℕ) : Run d m w n 0 := by
  induction n with
  | zero =>
    exact ⟨Eventually.of_forall fun _ _ _ _ _ => contDiffAt_const,1,one_pos,
      Eventually.of_forall fun _ _ _ _ _ => by simp⟩
  | succ n ih =>
    refine ⟨ih,fun o => ?_⟩
    rwa [show stepD m o 0 = 0 by ext; simp [stepD]]

lemma run_sum {ι : Type} {S : Finset ι} {A : ι → TraceFn N}
    (ha : ∀ i ∈ S, Run d m w n (A i)) : Run d m w n (∑ i ∈ S, A i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact run_zero ..
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha _ (Finset.mem_insert_self ..)).add (ih fun _ h => ha _ (Finset.mem_insert_of_mem h))

def blockSet (d : Data N) := Icc (0:ℝ) 1 ×ˢ panel d

def slowVar (m : Mode) (z : Coord N) : Coord N := (z.1,z.2.1,distVar m z.1 z.2.2)

def slowVec (m : Mode) (o : Letter N) (z : Coord N) : Coord N :=
  match o with
  | .scale => match m with
    | .fast => (z.1,0,z.2.2)
    | .trace _ => (z.1,0,0)
  | .base e => (0,e,0)
  | .line => match m with
    | .fast => (0,0,z.1)
    | .trace _ => 0

lemma slowVar_smooth (m : Mode) (z : Coord N) : ContDiffAt ℝ ∞ (slowVar m) z := by
  cases m <;> unfold slowVar <;> simp only [distVar] <;> fun_prop

lemma slowVec_smooth (m : Mode) (o : Letter N) (z : Coord N) :
    ContDiffAt ℝ ∞ (slowVec m o) z := by
  cases o <;> cases m <;> unfold slowVec <;> fun_prop

lemma slowVar_mem (hh : 0 < h ∧ h < 1) (hy : y ∈ d.surface) (hs : valid d m h s) :
    slowVar m (h,y,s) ∈ blockSet d := ⟨⟨hh.1.le,hh.2.le⟩,on_panel hy hs.1⟩

lemma slowVar_diff (m : Mode) (o : Letter N) (z : Coord N) :
    fderiv ℝ (slowVar m) z (vector m o z) = slowVec m o (slowVar m z) := by
  have hh : HasFDerivAt (fun p : Coord N => p.1) (ContinuousLinearMap.fst ℝ ℝ (E N × ℝ)) z :=
    hasFDerivAt_fst
  have hx := (hasFDerivAt_fst (𝕜 := ℝ) (p := z.2)).comp z hasFDerivAt_snd
  have hs := (hasFDerivAt_snd (𝕜 := ℝ) (p := z.2)).comp z hasFDerivAt_snd
  cases m with
  | fast =>
    rw [(show fderiv ℝ (slowVar Mode.fast) z = _ from (hh.prodMk (hx.prodMk (hh.mul hs))).fderiv)]
    cases o <;> simp [slowVec,slowVar,distVar,vector,add_apply,smul_apply,mul_comm]
  | trace σ =>
    rw [(show fderiv ℝ (slowVar (.trace σ)) z = _ from (hh.prodMk hasFDerivAt_snd).fderiv)]
    cases o <;> rfl

def CoefReg (d : Data N) (F : TraceFn N) := ∀ z ∈ blockSet d, ContDiffAt ℝ ∞ F z

lemma run_coeff (hd : Geometry d) (ha : CoefReg d F) (m : Mode) (n : ℕ) :
    Run d m 1 n (F ∘ slowVar m) := by
  induction n generalizing F with
  | zero =>
    have hc := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (panel_compact hd)
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (f := F)
      fun x hx => (ha _ hx).continuousAt.continuousWithinAt
    refine ⟨?_,|C|+1,by positivity,?_⟩
    · filter_upwards [small] with h hh y hy s hs
      exact (ha _ (slowVar_mem hh hy hs)).comp _ (slowVar_smooth _ _)
    filter_upwards [small] with h hh y hy s hs
    simp only [Function.comp_apply,Pi.one_apply,abs_one,mul_one,← Real.norm_eq_abs]
    exact (hC _ (slowVar_mem hh hy hs)).trans (by simp [Real.norm_eq_abs]; linarith [le_abs_self C])
  | succ n ih =>
    refine ⟨ih ha,fun o => ?_⟩
    let A : TraceFn N := fun z => fderiv ℝ F z (slowVec m o z)
    have hr : CoefReg d A := fun z hz =>
      ((ha z hz).fderiv_right (by simp)).clm_apply (slowVec_smooth m o z)
    refine (ih hr).congr ?_
    filter_upwards [small] with h hh y hy s hs
    filter_upwards [(slowVar_smooth m (h,y,s)).continuousAt.eventually
      (((ha _ (slowVar_mem hh hy hs)).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp))]
      with z hz
    rw [stepD,fderiv_comp _ (hz.differentiableAt one_ne_zero)
      ((slowVar_smooth m z).differentiableAt (by simp)),ContinuousLinearMap.comp_apply,slowVar_diff]
    rfl


def atBase (p : Field N) (z : Coord N) := p z.2.1

lemma run_base {p : Field N} (hd : Geometry d) (hp : Smooth d.surface p) (m : Mode) (n : ℕ) :
    Run d m 1 n (atBase p) :=
  run_coeff (F := atBase p) hd
    (fun z hz => (hp _ hz.2.1).comp (f := fun z : Coord N => z.2.1) z contDiffAt_snd.fst) m n

lemma run_const (d : Data N) (m : Mode) (n : ℕ) (c : ℝ) : Run d m 1 n (fun _ => c) := by
  induction n with
  | zero =>
    refine ⟨Eventually.of_forall fun _ _ _ _ _ => contDiffAt_const,|c|+1,by positivity,
      Eventually.of_forall fun _ _ _ _ _ => ?_⟩
    simp
  | succ n ih =>
    refine ⟨ih,fun o => ?_⟩
    rw [show stepD m o (fun _ => c) = 0 by ext; simp [stepD]]
    exact run_zero ..

lemma Run.scale (hf : Run d m w n F) (c : ℝ) : Run d m w n (fun z => c * F z) :=
  (run_const d m n c).unit_mul hf

lemma Run.sub (hf : Run d m w n F) (hg : Run d m w n G) : Run d m w n (F-G) := by
  rw [show F-G = F + fun z => (-1:ℝ)*G z by ext; simp [sub_eq_add_neg]]
  exact hf.add (hg.scale _)

def powerT (i : ℕ) : TraceFn N := fun z => z.1^i

lemma run_power (d : Data N) (m : Mode) (n i : ℕ) :
    Run d m (fun h _ => h^i) n (powerT i) := by
  have h (n : ℕ) : Run d m (fun h _ => h) n (Prod.fst : TraceFn N) := by
    induction n with
    | zero =>
      exact ⟨Eventually.of_forall fun _ _ _ _ _ => contDiffAt_fst,
        1,one_pos,Eventually.of_forall fun _ _ _ _ _ => by simp⟩
    | succ n ih =>
      refine ⟨ih,fun o => ?_⟩
      have he (o : Letter N) : stepD m o Prod.fst = fun z => (vector m o z).1 := by
        ext z
        rw [stepD,hasFDerivAt_fst.fderiv]
        rfl
      rw [he]
      cases o with
      | scale => exact ih
      | base => exact run_zero ..
      | line => cases m <;> exact run_zero ..
  induction i with
  | zero => unfold powerT; simp only [pow_zero]; exact run_const d m n 1
  | succ i ih =>
    unfold powerT at ih ⊢; simp only [pow_succ]; exact ih.mul (h n)

end Corner.RefBuild
