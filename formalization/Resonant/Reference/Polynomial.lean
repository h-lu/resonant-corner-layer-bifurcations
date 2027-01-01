module
public import Resonant.Reference.Sides
public import Resonant.Reference.Truncate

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
variable {W : Coeff N} {l : ℕ} {A : ℕ → Family N} {e : Line}

lemma Est.times (hf : Est K L a f) (hg : Est K L b g) (hc : c ≤ a+b) :
    Est K L c (fun h x => f h x * g h x) := (hf.mul hg).lower hc

lemma Est.plus (hf : Est K L a f) (hg : Est K L a g) :
    Est K L a (fun h x => f h x + g h x) := hf.add hg

lemma Est.minus (hf : Est K L a f) (hg : Est K L a g) :
    Est K L a (fun h x => f h x - g h x) := hf.sub hg

lemma est_sum {I : Finset ι} {F : ℝ → E N → ι → ℝ}
    (hf : ∀ i ∈ I, Est K L a (fun h x => F h x i)) :
    Est K L a (fun h x => ∑ i ∈ I, F h x i) :=
  Est.series (F := fun i h x => F h x i) hf

lemma est_pow (he : Est K L b (fun h _ => e h)) (i : ℕ) :
    Est K L (i*b) (fun h _ => (e h)^i) := by
  induction i with
  | zero => simpa using const_est K L 1
  | succ i ih =>
    simp only [pow_succ]
    exact ih.times he (by push_cast; linarith)

lemma est_trunc (he : Est K L b (fun h _ => e h)) (hb : 0 ≤ b)
    (hA : ∀ i, Est K L a (A i)) (l : ℕ) :
    Est K L a (fun h x => trunc l (e h) (fun i => A i h x)) := by
  unfold trunc
  refine Est.series (F := fun i h x => (e h)^i * A i h x) fun i _ => ?_
  exact (est_pow he i).times (hA i) (le_add_of_nonneg_left (by positivity))

lemma est_top (he : Est K L b (fun h _ => e h)) (hb : 0 ≤ b)
    (hA : ∀ i, Est K L a (A i)) (l : ℕ) :
    Est K L (a+a) (fun h x => top l (e h) (fun i => A i h x)) := by
  unfold top
  let B := fun i j h x =>
    if l < i+j then (e h)^(i+j-(l+1)) * A i h x * A j h x else 0
  refine Est.series (F := fun i h x => ∑ j ∈ Finset.range (l+1), B i j h x)
    fun i _ => Est.series (F := B i) fun j _ => ?_
  unfold B
  split_ifs
  · exact ((est_pow he (i+j-(l+1))).times (hA i)
      (le_add_of_nonneg_left (by positivity))).times (hA j) le_rfl
  exact zero_est K L _

lemma id_est (K : Set (E N)) (L : ℝ) : Est K L 1 (fun h _ => h) := by
  simpa using pow_est K L 1

lemma est_incr (he : Est K L b (fun h _ => e h)) (hA : Est K L a (A (l+1))) :
    Est K L ((l+1:ℕ)*b+a) (fun h x => trunc (l+1) (e h) (fun i => A i h x) -
      trunc l (e h) (fun i => A i h x)) := by
  simp only [trunc,Finset.sum_range_succ _ (l+1),add_sub_cancel_left]
  exact (est_pow he _).mul hA

lemma est_trunc_tail (he : Est K L b (fun h _ => e h)) (hb : 0 ≤ b)
    (hA : ∀ i, Est K L a (A (i+1))) (l : ℕ) :
    Est K L (b+a) (fun h x => trunc l (e h) (fun i => A i h x) - A 0 h x) := by
  simp only [trunc,Finset.sum_range_succ',pow_zero,one_mul,add_sub_cancel_right]
  refine Est.series (F := fun i h x => (e h)^(i+1) * A (i+1) h x) fun i _ => ?_
  refine (est_pow he (i+1)).times (hA i) (add_le_add_left ?_ a)
  push_cast
  nlinarith [(show (0:ℝ) ≤ i by positivity)]

end Corner.RefBuild
