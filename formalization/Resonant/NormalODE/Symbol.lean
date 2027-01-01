module
public import Resonant.NormalODE.Algebra

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {V f g u w : Line} {v : Normal} {a b c r s t δ : ℝ}

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G : X → Line} {σ : ℝ} {m n : ℤ} {i j k : ℕ}

variable {p q : X → ℝ}



lemma Symbol.congr (h : Symbol O σ m F) (ho : IsOpen O) (he : EqOn G F O) :
    Symbol O σ m G := fun j => (h j).congr ho fun _ hx =>
  congrArg (iteratedDeriv j) (he hx)

lemma Symbol.plus (h : Symbol O σ m F) (g : Symbol O σ m G) (ho : IsOpen O) :
    Symbol O σ m (F+G) := by
  intro j
  refine ((h j).add (g j) ho).congr ho fun x hx => ?_
  ext t
  exact iteratedDeriv_add ((h.reg.slice hx).contDiffAt.of_le (by simp))
    ((g.reg.slice hx).contDiffAt.of_le (by simp))

lemma Symbol.mul (h : Symbol O σ m F) (g : Symbol O σ n G) (ho : IsOpen O) :
    Symbol O σ (m+n) (F*G) := by
  intro j
  let u := fun i => coeff (fun _ : X => (j.choose i : ℝ)) * (rd F i * rd G (j-i))
  have hh (i : ℕ) (hi : i ∈ Finset.range (j+1)) : Order O σ (m+n-j) (u i) := by
    have hl := Finset.mem_range.mp hi
    have he := ((h i).mul (g (j-i)) ho).by_coeff (p := fun _ => (j.choose i : ℝ))
      (fun _ _ => contDiffAt_const) ho
    rwa [show m-(i:ℤ)+(n-((j-i:ℕ):ℤ)) = m+n-j by omega] at he
  refine (Order.sum ho hh).congr ho fun x hx => ?_
  ext t
  rw [rd,Pi.mul_apply,iteratedDeriv_mul ((h.reg.slice hx).contDiffAt.of_le (by simp))
    ((g.reg.slice hx).contDiffAt.of_le (by simp))]
  simp [u,Finset.sum_apply,rd,coeff,mul_assoc]

lemma Symbol.by_coeff (h : Symbol O σ m F) (hp : ∀ x ∈ O, ContDiffAt ℝ ∞ p x)
    (ho : IsOpen O) : Symbol O σ m (coeff p * F) := by
  intro j
  refine ((h j).by_coeff hp ho).congr ho fun x _ => ?_
  ext t
  exact iteratedDeriv_const_mul_field (p x) (F x)

lemma Symbol.minus (h : Symbol O σ m F) (g : Symbol O σ m G) (ho : IsOpen O) :
    Symbol O σ m (F-G) := by
  have ht := h.plus (g.by_coeff (p := fun _ => -1) (fun _ _ => contDiffAt_const) ho) ho
  exact ht.congr ho fun x _ => by ext; simp [coeff,sub_eq_add_neg]

lemma Symbol.line (h : Symbol O σ m F) (j : ℕ) : Symbol O σ (m-j) (rd F j) := by
  intro i
  have hh := h (i+j)
  rw [Nat.cast_add,show m-((i:ℤ)+j) = m-j-i by ring] at hh
  have he : rd F (i+j) = rd (rd F j) i := by ext; simp [rd,iteratedDeriv_eq_iterate,Function.iterate_add_apply]
  rwa [he] at hh

lemma Symbol.dir (h : Symbol O σ m F) (ho : IsOpen O) (e : X) :
    Symbol O σ m (pd F e) :=
  fun j => ((h j).dir e).congr ho fun _ hx => (h.reg.commute ho hx e j).symm

lemma Symbol.zero (O : Set X) (σ : ℝ) (m : ℤ) : Symbol O σ m 0 := by
  intro j
  rw [show rd (0 : X → Line) j = 0 by ext; simp [rd]]
  exact NormalODE.zero .. 

lemma Symbol.sum {ι : Type} {s : Finset ι} {f : ι → X → Line} (ho : IsOpen O)
    (h : ∀ i ∈ s, Symbol O σ m (f i)) : Symbol O σ m (∑ i ∈ s,f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Symbol.zero _ _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).plus (ih fun _ hx =>
      h _ (Finset.mem_insert_of_mem hx)) ho


end Corner.NormalODE

