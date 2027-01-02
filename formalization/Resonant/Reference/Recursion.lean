module
public import Resonant.Reference.Operator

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


/-- Successive choices with finite dependence, allowing different bounds at
every order. An unused part of a prefix is never queried. -/
lemma recursion {α : Type} [Inhabited α] (B : ℕ → α → Prop)
    (Q : ℕ → (ℕ → α) → α → Prop)
    (hd : ∀ j f g, (∀ i < j, f i = g i) → Q j f = Q j g)
    (hs : ∀ j f, (∀ i < j, B i (f i)) → ∃ a, B j a ∧ Q j f a) :
    ∃ f, (∀ j, B j (f j)) ∧ ∀ j, Q j f (f j) := by
  choose! pick hp using hs
  let u : ℕ → (ℕ → α) := Nat.rec (fun _ => default)
    (fun j a => Function.update a j (pick j a))
  have hadd (j : ℕ) : u (j+1) = Function.update (u j) j (pick j (u j)) := rfl
  let f := fun j => pick j (u j)
  have hpre (n : ℕ) : ∀ i < n, u n i = f i := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro i hi
      rw [hadd]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
      · rw [Function.update_of_ne hl.ne]; exact ih i hl
      rw [Function.update_self]
  have hb (j : ℕ) : ∀ i < j, B i (u j i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro i hi
      rw [hadd]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
      · rw [Function.update_of_ne hl.ne]; exact ih i hl
      rw [Function.update_self]
      exact (hp _ _ ih).1
  refine ⟨f,fun j => (hp j _ (hb j)).1,fun j => ?_⟩
  rw [← hd j _ _ (hpre j)]
  exact (hp j _ (hb j)).2

def cross {α : Type} [NonUnitalNonAssocSemiring α] (W : ℕ → α) (j : ℕ) :=
  ∑ i ∈ Finset.range j, W (i+1) * W (j-i)

lemma cross_congr {α : Type} [NonUnitalNonAssocSemiring α] {f g : ℕ → α}
    (he : ∀ i < j+1, f i = g i) : cross f j = cross g j := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [he _ (by omega),he (j-i) (by omega)]

def idx : ℕ → ℤ
  | 0 => 1
  | 1 => -1
  | _+2 => 0

def source (ρ f : Field N) (W : Coeff N) (j : ℕ) :=
  mixed ρ (W j) + (if j = 0 then coeff f else slow (W (j-1))) - cross W j

lemma source_congr {A B : Coeff N} (he : ∀ i < j+1, A i = B i) :
    source ρ p A j = source ρ p B j := by
  rw [source,source,he j (by omega),he (j-1) (by omega),cross_congr he]

lemma source_bound {W : Coeff N} (ho : IsOpen O) (hr : Smooth O ρ) (hf : Smooth O p)
    (hw : ∀ i < j+1, Both O (idx i) (W i)) : Both O (idx (j+1)+1) (source ρ p W j) := by
  cases j with
  | zero =>
    simp only [source,cross,Finset.range_zero,Finset.sum_empty,sub_zero,ite_true,idx,
      neg_add_cancel]
    exact (mixed_bound ho hr (hw 0 (by omega))).plus (both_const hf) ho
  | succ j =>
    have hn (i : ℕ) : idx (i+1) ≤ 0 := by cases i <;> norm_num [idx]
    have hm (i : ℕ) : idx i ≤ 1 := by
      cases i
      · exact le_rfl
      exact (hn _).trans (by decide)
    simp only [source,Nat.succ_ne_zero,ite_false,
      Nat.add_sub_cancel,idx,zero_add]
    refine (((mixed_bound ho hr (hw (j+1) (by omega))).mono (by have := hn j; omega)).plus
      ((slow_bound ho (hw j (by omega))).mono (hm j)) ho).minus ?_ ho
    apply both_sum ho
    intro i hi
    have hh := Finset.mem_range.mp hi
    exact ((hw (i+1) (by omega)).mul (hw (j+1-i) (by omega)) ho).mono
      (by have := hn i; have := hm (j+1-i); omega)


structure Inner (v : Normal) (d : Data N) (O S : Set (E N)) (ρ p q : Field N)
    (W : Coeff N) : Prop where
  bound : ∀ i, Both O (idx i) (W i)
  lead : W 0 = branch v S p
  tails : LinearEnds O q (W 0)
  base : ∀ x ∈ O, ∀ s, -rd (W 0) 2 x s + (W 0 x s)^2 = (q x*s)^2
  step : ∀ i, ∀ x ∈ O, act (W 0) (W (i+1)) x = source ρ (Lap d.p) W i x

lemma inner_exists (hv : Calibrated v) (hs : Split O S) (hp : Positive O p)
    (hq : Positive O q) (hpq : ∀ x ∈ O, p x^3 = q x) (hr : Smooth O ρ)
    (hf : Smooth O (Lap d.p)) : ∃ W, Inner v d O S ρ p q W := by
  let Q : ℕ → Coeff N → (E N → Line) → Prop
    | 0,_,Y => Y = branch v S p
    | j+1,W,Y => ∀ x ∈ O, act (branch v S p) Y x = source ρ (Lap d.p) W j x
  have hd : ∀ j f g, (∀ i < j, f i = g i) → Q j f = Q j g := by
    rintro (_|j) f g he
    · rfl
    dsimp [Q]
    rw [source_congr (ρ := ρ) (p := Lap d.p) he]
  have ht := ends hv hs hp hpq
  have he (j : ℕ) (W : Coeff N) (hw : ∀ i < j, Both O (idx i) (W i)) :
      ∃ Y, Both O (idx j) Y ∧ Q j W Y := by
    cases j with
    | zero => exact ⟨_,ht.symbol hq hs.op,rfl⟩
    | succ j =>
      have h := source_bound hs.op hr hf hw
      have hi := solve_branch hv hs hp hq hpq h (by cases j <;> norm_num [idx])
        (by cases j <;> norm_num [idx])
      rw [add_sub_cancel_right] at hi
      exact hi
  obtain ⟨W,hw,hQ⟩ := recursion (fun j => Both O (idx j)) Q hd he
  have h0 : W 0 = branch v S p := hQ 0
  refine ⟨W,hw,h0,h0.symm ▸ ht,?_,?_⟩
  · rw [h0]
    exact fun x hx s => lead_equation hv S (hpq x hx) s
  intro i
  rw [h0]
  exact hQ (i+1)

end Corner.RefBuild
