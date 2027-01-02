module
public import Resonant.Reference.Estimates

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {f g u w : Family N} {a b c L M : ℝ} {o : Option (Fin N)} {ι : Type}

def fixed (p : Field N) : Family N := fun _ => p
def hpwr (a : ℝ) : Family N := fun h _ => h^a

lemma zero_est (K : Set (E N)) (L a : ℝ) : Est K L a 0 := by
  intro k
  induction k generalizing a with
  | zero =>
    refine ⟨Eventually.of_forall fun _ _ _ => contDiffAt_const,1,one_pos,?_⟩
    filter_upwards [small] with h hh x _
    simp only [Pi.zero_apply,abs_zero,one_mul]
    exact Real.rpow_nonneg hh.1.le _
  | succ k ih =>
    refine ⟨ih a,fun o => ?_⟩
    rw [show actD o (0 : Family N) = 0 by cases o <;> ext <;> simp [actD,df]]
    exact ih _

lemma fixed_est (hc : IsCompact K) (hp : Smooth K p) : Est K 0 0 (fixed p) := by
  intro k
  induction k generalizing p with
  | zero =>
    have hd : ContinuousOn p K := fun x hx => (hp x hx).continuousAt.continuousWithinAt
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hd
    refine ⟨Eventually.of_forall fun h x hx => (hp x hx).comp (f := Prod.snd) (h,x) contDiffAt_snd,
      |C|+1,by positivity,Eventually.of_forall fun h x hx => ?_⟩
    rw [Real.rpow_zero,mul_one,← Real.norm_eq_abs]
    exact (hC x hx).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  | succ k ih =>
    refine ⟨ih hp,fun o => ?_⟩
    cases o with
    | none =>
      rw [show actD none (fixed p) = 0 by ext; simp [actD,fixed]]
      exact zero_est ..
    | some i =>
      rw [cost,sub_zero]
      exact ih (p := df p (axis i)) (NormalODE.SmoothOn.dir hp _)

lemma const_est (K : Set (E N)) (L c : ℝ) :
    Est K L 0 (fun _ _ => c) := by
  intro k
  induction k with
  | zero =>
    refine ⟨Eventually.of_forall fun _ _ _ => contDiffAt_const, |c|+1,by positivity,?_⟩
    exact Eventually.of_forall fun h _ _ => by simp
  | succ n ih =>
    refine ⟨ih,fun o => ?_⟩
    rw [show actD o (fun _ _ => c : Family N) = 0 by cases o <;> ext <;> simp [actD,df]]
    exact zero_est ..
lemma Est.neg (hf : Est K L a f) : Est K L a (-f) := by
  have h := (const_est K L (-1)).mul hf
  rw [zero_add,show (fun _ _ => (-1:ℝ)) * f = -f by ext; simp] at h
  exact h

lemma Est.sub (hf : Est K L a f) (hg : Est K L a g) : Est K L a (f-g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

lemma Est.sum {I : Finset ι} {F : ι → Family N} (hf : ∀ i ∈ I, Est K L a (F i)) :
    Est K L a (∑ i ∈ I, F i) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_est K L a
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma Est.series {I : Finset ι} {F : ι → Family N} (hf : ∀ i ∈ I, Est K L a (F i)) :
    Est K L a (fun h x => ∑ i ∈ I, F i h x) := by
  rw [show (fun h x => ∑ i ∈ I, F i h x) = ∑ i ∈ I, F i by ext; simp [Finset.sum_apply]]
  exact Est.sum hf

lemma rpow_act (hh : 0 < h) (a : ℝ) :
    h * deriv (fun t : ℝ => t^a) h = a * h^a := by
  rw [(Real.hasDerivAt_rpow_const (Or.inl hh.ne')).deriv,
    Real.rpow_sub hh,Real.rpow_one]
  field_simp

lemma hpwr_est (K : Set (E N)) (L a : ℝ) : Est K L a (hpwr a) := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_,1,one_pos,?_⟩
    · filter_upwards [small] with h hh x _
      exact contDiffAt_fst.rpow_const_of_ne hh.1.ne'
    filter_upwards [small] with h hh x _
    exact (abs_of_pos (Real.rpow_pos_of_pos hh.1 a)).trans_le (by simp)
  | succ k ih =>
    refine ⟨ih,fun o => ?_⟩
    cases o with
    | none =>
      rw [cost,sub_zero]
      have hz := ((const_est K L a k).mul ih)
      rw [zero_add] at hz
      exact hz.congr (near_on (subset_univ _) isOpen_univ fun _ hh _ _ => (rpow_act hh a).symm)
    | some i =>
      rw [show actD (some i) (hpwr a) = 0 by ext; unfold hpwr; simp [actD,df]]
      exact zero_est ..

lemma pow_est (K : Set (E N)) (L : ℝ) (i : ℕ) : Est K L i (fun h _ => h^i) := by
  rw [show (fun h _ => h^i : Family N) = hpwr (i:ℝ) by ext; unfold hpwr; simp]
  exact hpwr_est K L i

end Corner.RefBuild
