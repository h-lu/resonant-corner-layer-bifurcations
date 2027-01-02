module
public import Resonant.SeedSeries.Inverse

@[expose] public noncomputable section
namespace Corner.SeedSeries
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z F G : E N → Line} {W : Coeff N}
open Shell ShellInvariant
variable {S T P : Field N → Prop} {J : Retraction v}

def tensor (p : Field N) (f : Line) : E N → Line := fun x => p x • f

inductive Span (O : Set (E N)) (S : Field N → Prop) : (E N → Line) → Prop
  | zero : Span O S 0
  | atom {p : Field N} {f : Line} (hp : Smooth O p) (hs : S p) (hf : Admissible f) : Span O S (tensor p f)
  | add {Y Z : E N → Line} (hy : Span O S Y) (hz : Span O S Z) : Span O S (Y+Z)
  | congr {Y Z : E N → Line} (hy : Span O S Y) (he : EqOn Z Y O) : Span O S Z

lemma Span.at_point (hy : Span O S Y) (hx : x ∈ O) : Admissible (Y x) := by
  induction hy with
  | zero => exact Admissible.const 0
  | atom _ _ hf => exact hf.smul _
  | add _ _ hi hj => exact hi.add hj
  | congr _ he hi => rwa [he hx]

lemma Span.reg (hy : Span O S Y) (ho : IsOpen O) : NormalODE.Reg O Y := by
  induction hy with
  | zero => exact fun _ _ _ => contDiffAt_const
  | atom hp _ hf =>
    exact fun x hx t => ((hp _ hx).comp (f := Prod.fst) (x,t) contDiffAt_fst).mul
      (hf.reg.contDiffAt.comp (f := Prod.snd) (x,t) contDiffAt_snd)
  | add _ _ hi hj => exact hi.add hj
  | congr _ he hi => exact hi.congr ho he

lemma Span.neg (hy : Span O S Y) : Span O S (-Y) := by
  induction hy with
  | zero => rw [neg_zero]; exact .zero
  | atom hp hs hf => exact (Span.atom hp hs hf.neg).congr fun x _ => by simp [tensor]
  | add _ _ hi hj => rw [neg_add]; exact hi.add hj
  | congr _ he hi => exact hi.congr fun _ hx => congrArg Neg.neg (he hx)

lemma Span.sub (hy : Span O S Y) (hz : Span O S Z) : Span O S (Y-Z) := by
  rw [sub_eq_add_neg]
  exact hy.add hz.neg

lemma Span.sum {α : Type} {f : α → E N → Line} {t : Finset α}
    (hf : ∀ i ∈ t, Span O S (f i)) : Span O S (∑ i ∈ t, f i) := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih (fun i hi => hf _ (Finset.mem_insert_of_mem hi)))

lemma Span.lift (hy : Span O S Y)
    (hp : ∀ p f, Smooth O p → S p → Admissible f → Span O T (tensor p f)) :
    Span O T Y := by
  induction hy with
  | zero => exact .zero
  | atom h s f => exact hp _ _ h s f
  | add _ _ hi hj => exact hi.add hj
  | congr _ he hi => exact hi.congr he

lemma Span.mul (hy : Span O S Y) (hz : Span O T Z)
    (hm : ∀ p q, S p → T q → P (p*q)) : Span O P (Y*Z) := by
  induction hy with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ hi hj => rw [add_mul]; exact hi.add hj
  | congr _ he hi => exact hi.congr fun x hx => congrArg (· * Z x) (he hx)
  | @atom p f h s hf =>
    induction hz with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ hi hj => rw [mul_add]; exact hi.add hj
    | congr _ he hi => exact hi.congr fun x hx => congrArg (tensor p f x * ·) (he hx)
    | @atom q g hq t hg =>
      refine (Span.atom (fun _ hx => (h _ hx).mul (hq _ hx)) (hm _ _ s t)
        (hf.mul hg)).congr fun x _ => ?_
      ext r
      simp only [tensor,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
      ring

end Corner.SeedSeries
