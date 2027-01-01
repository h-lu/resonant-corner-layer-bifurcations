module
public import Resonant.NormalODE.Series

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

def Recurrence (O : Set X) (p : X → ℝ) (m : ℤ) (a b : Series X) :=
  ∀ σ, Side σ → ∀ k, ∀ x ∈ O,
    let t := (m : ℝ) + 2 - (k : ℕ)
    2*p x*b σ k x = a σ k x + if 3 ≤ k then t*(t-1)*b σ (k-3) x else 0

/-- Write the recurrence by cases on the first three indices so that
the recursive call is structurally smaller. -/
def quotient (p : X → ℝ) (m : ℤ) (a : Series X) (σ : ℝ) : ℕ → X → ℝ
  | 0 => fun x => a σ 0 x / (2*p x)
  | 1 => fun x => a σ 1 x / (2*p x)
  | 2 => fun x => a σ 2 x / (2*p x)
  | k+3 => fun x =>
    let t := (m : ℝ) + 2 - ((k+3 : ℕ) : ℝ)
    (a σ (k+3) x + t*(t-1)*quotient p m a σ k x) / (2*p x)

lemma divide_regular (hp : Positive O p) (ha : Regular O a) (m : ℤ) :
    Regular O (quotient p m a) := by
  intro σ hσ k x hx
  have hp' := (hp.2 x hx).ne'
  have hd := (contDiffAt_const (c := (2:ℝ))).mul (hp.1 x hx)
  have hn : (2:ℝ)*p x ≠ 0 := mul_ne_zero two_ne_zero hp'
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 | 1 | 2 => rw [quotient]; exact (ha _ hσ _ x hx).div hd hn
    | k+3 =>
      rw [quotient]
      exact ((ha _ hσ _ x hx).add (contDiffAt_const.mul (ih k (by omega)))).div hd hn

lemma divide_recurrence (hp : Positive O p) (m : ℤ) (a : Series X) :
    Recurrence O p m a (quotient p m a) := by
  intro σ _ k x hx
  have hn : 2*p x ≠ 0 := mul_ne_zero two_ne_zero (hp.2 x hx).ne'
  dsimp only
  match k with
  | 0 | 1 | 2 => norm_num [quotient,mul_div_cancel₀ _ hn]
  | k+3 =>
    rw [quotient,mul_div_cancel₀ _ hn,ite_eq_left (by omega),Nat.add_sub_cancel]

def defect (σ : ℝ) (m : ℤ) (b : Series X) (k : ℕ) := rd (mono σ (m-1) b k) 2

lemma Regular.defect_symbol (hb : Regular O b) (ho : IsOpen O) (hσ : Side σ)
    (m : ℤ) (k : ℕ) : Symbol O σ (m-3-k) (defect σ m b k) := by
  simpa only [defect,show m - 1 - (k:ℤ) - (↑(2:ℕ) : ℤ) = m-3-k by omega] using
    (hb.term ho hσ (m-1) k).line 2

lemma Regular.last_three (hb : Regular O b) (ho : IsOpen O) (hσ : Side σ) (m : ℤ) (l : ℕ) :
    Symbol O σ (m-l) (∑ k ∈ Finset.Ico (l-3) l, defect σ m b k) := by
  exact Symbol.sum ho fun k hk =>
    (hb.defect_symbol ho hσ m k).mono (by have := Finset.mem_Ico.mp hk; omega)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma mono_eq (hσ : Side σ) (ht : 2 < t) (m : ℤ) (b : Series X) (k : ℕ) (x : X) :
    mono σ m b k x (σ*t) = b σ k x * t^(m-k) := by
  simp only [mono,Pi.mul_apply,coeff,cap,hσ.twice,step_high _ ht.le]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma defect_eq (hσ : Side σ) (ht : 2 < t) (m : ℤ) (b : Series X) (k : ℕ) (x : X) :
    defect σ m b k x (σ*t) =
      let w := (m : ℝ) + 2 - ((k+3:ℕ):ℝ)
      w*(w-1)*b σ k x * t^(m-((k+3:ℕ):ℤ)) := by
  change iteratedDeriv 2 (fun s => b σ k x * cap σ (m-1-k) s) (σ*t) = _
  rw [iteratedDeriv_const_mul_field,cap_rd hσ,sq,hσ.sq,one_mul,hσ.twice,step_second _ ht,
    show m-1-k-2 = m-((k+3:ℕ):ℤ) by omega]
  push_cast
  ring

end Corner.NormalODE
