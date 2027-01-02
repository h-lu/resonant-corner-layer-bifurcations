module
public import Resonant.NormalODE.Divide

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G U : X → Line} {σ t s : ℝ}
    {m n : ℤ} {i j k l : ℕ} {p q : X → ℝ} {u f V : Line}


variable {a b : Series X}

def act (U F : X → Line) := fun x => A (U x) (F x)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma act_as (U F : X → Line) :
    act U F = coeff (fun _ : X => 2) * (U*F) - rd F 2 := by
  ext x s
  simp [act, A, coeff, rd]
  ring

lemma Reg.act_reg (hU : Reg O U) (h : Reg O F) : Reg O (act U F) := by
  rw [act_as]
  have hc : Reg O (coeff fun _ : X => 2) := fun _ _ _ => contDiffAt_const
  exact (hc.mul (hU.mul h)).sub (h.line 2)

lemma Symbol.act (hU : Symbol O σ 1 U) (h : Symbol O σ (m-1) F) (ho : IsOpen O) :
    Symbol O σ m (NormalODE.act U F) := by
  rw [act_as]
  exact (((hU.mul h ho).mono (n := m) (by omega)).by_coeff (fun _ _ => contDiffAt_const) ho).minus
    ((h.line 2).mono (by omega)) ho

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma part_second (σ : ℝ) (m : ℤ) (b : Series X) (l : ℕ) (x : X) (s : ℝ) :
    iteratedDeriv 2 (part σ (m-1) b l x) s =
      ∑ k ∈ Finset.range l, defect σ m b k x s := by
  rw [part,Finset.sum_apply]
  exact iteratedDeriv_sum (f := fun k => mono σ (m-1) b k x) (n := 2)
    (fun k _ => contDiffAt_const.mul ((cap_inf _ _).of_le (by simp)).contDiffAt)

def model (p : X → ℝ) (σ : ℝ) := coeff p * fun _ : X => cap σ 1

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma Recurrence.balance (h : Recurrence O p m a b) (hσ : Side σ)
    (ht : 2 < t) (hx : x ∈ O) (l : ℕ) :
    2 * model p σ x (σ*t) * part σ (m-1) b l x (σ*t) =
      part σ m a l x (σ*t) + ∑ k ∈ Finset.range (l-3), defect σ m b k x (σ*t) := by
  have hpos : 0 < t := by linarith
  have hm : model p σ x (σ*t) = p x*t := by
    simp [model,coeff,cap,hσ.twice,step_high _ ht.le]
  rw [hm]
  induction l with
  | zero => simp [part]
  | succ l ih =>
    have step (m : ℤ) (a : Series X) :
        part σ m a (l+1) x (σ*t) = part σ m a l x (σ*t) + a σ l x * t^(m-l) := by
      rw [part,Finset.sum_range_succ,Pi.add_apply,Pi.add_apply,mono_eq hσ ht,part]
    have hdiv := h σ hσ l x hx
    dsimp only at hdiv
    have pow : t * t^(m-1-l) = t^(m-l) := by
      simpa using (zpow_add₀ hpos.ne' (1:ℤ) (m-1-l)).symm.trans
        (congrArg (fun z : ℤ => t^z) (by omega : 1+(m-1-l) = m-l))
    rw [step,step,mul_add,ih,show 2*(p x*t)*(b σ l x*t^(m-1-l)) =
      2*p x*b σ l x * t^(m-l) by rw [← pow]; ring, hdiv]
    by_cases h3 : 3 ≤ l
    · rw [ite_eq_left h3,show l+1-3 = l-3+1 by omega, Finset.sum_range_succ,
        defect_eq hσ ht,Nat.sub_add_cancel h3]
      ring
    · rw [ite_eq_right h3,show l+1-3 = l-3 by omega]
      ring

lemma cancelled (h : Recurrence O p m a b) (hp : Positive O p) (ho : IsOpen O)
    (ha : Regular O a) (hb : Regular O b) (hσ : Side σ) (l : ℕ) :
    Symbol O σ (m-l) (part σ m a l - act (model p σ) (part σ (m-1) b l)) := by
  have hm := ((cap_symbol O hσ 1).by_coeff hp.1 ho).reg
  have hs (m : ℤ) {a : Series X} (h : Regular O a) : Reg O (part σ m a l) :=
    (Symbol.sum (m := m) (s := Finset.range l) ho fun k _ =>
      (h.term ho hσ m k).mono (by omega)).reg
  refine (hb.last_three ho hσ m l).agree ho hσ
    ((hs _ ha).sub (hm.act_reg (hs _ hb))) ?_
  filter_upwards [eventually_gt_atTop (2:ℝ)] with t ht x hx
  simp only [Finset.sum_apply, Pi.sub_apply, act, A, part_second,h.balance hσ ht hx]
  rw [Finset.sum_Ico_eq_sub _ (Nat.sub_le l 3)]
  ring

end Corner.NormalODE
