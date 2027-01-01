module
public import Resonant.Reference.Scale

@[expose] public noncomputable section
namespace Corner.PulseScale
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild NormalODE
variable {N i j k n l : ℕ} {d : Data N} {x y z : E N} {v : Normal}
  {D E' K O S : Set (E N)} {p q ρ φ : Field N} {A B W : Coeff N}
  {U V F : Family N} {h t a b s r : ℝ} {χ χb : Line}
  {Y Z : E N → Line}
variable {f g u w : Family N} {o : Option (Fin N)} {c C : ℝ} {m : ℤ}

/-- A finite power of the normal coordinate may absorb growth. The power
can depend on the derivative word, but cannot depend on h or the point. -/
def Weak (K : Set (E N)) (ρ : Field N) (a : ℝ) (f : Family N) :=
  ∃ m : ℕ, Size K a ((fixed ρ)^m * f)

def Tier (K : Set (E N)) (ρ : Field N) : ℕ → ℝ → Family N → Prop
  | 0, a, f => Nice K f ∧ Weak K ρ a f
  | n+1, a, f => Tier K ρ n a f ∧ ∀ o, Tier K ρ n a (actD o f)

def Slow (K : Set (E N)) (ρ : Field N) (a : ℝ) (f : Family N) :=
  ∀ n, Tier K ρ n a f

lemma bump (hf : Size K a (fixed ρ ^ n * f)) (hr : Size K 0 (fixed ρ)) (j : ℕ) :
    Size K a (fixed ρ ^ (n+j) * f) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    have he := hr.mul ih
    rw [zero_add,← mul_assoc,← pow_succ'] at he
    exact he

lemma Weak.add (hf : Weak K ρ a f) (hg : Weak K ρ a g) (hr : Size K 0 (fixed ρ)) :
    Weak K ρ a (f+g) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  refine ⟨i+j,?_⟩
  rw [mul_add]
  exact (bump hi hr j).add (by rw [add_comm i j]; exact bump hj hr i)

lemma Weak.mul (hf : Weak K ρ a f) (hg : Weak K ρ b g) :
    Weak K ρ (a+b) (f*g) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  exact ⟨i+j,by rw [pow_add,mul_mul_mul_comm]; exact hi.mul hj⟩

lemma Tier.smooth (hf : Tier K ρ n a f) : Nice K f := by
  induction n with
  | zero => exact hf.1
  | succ _ ih => exact ih hf.1

lemma Tier.congr (hf : Tier K ρ n a f) (he : RefBuild.Near K f g) : Tier K ρ n a g := by
  induction n generalizing f g with
  | zero =>
    obtain ⟨j,C,hC,hh⟩ := hf.2
    refine ⟨hf.1.congr he,j,C,hC,?_⟩
    filter_upwards [he,hh] with h he hh x hx
    rw [Pi.mul_apply,Pi.mul_apply,show g h x = f h x from (he _ hx).eq_of_nhds.symm]
    exact hh _ hx
  | succ _ ih => exact ⟨ih hf.1 he, fun o => ih (hf.2 o) (he.act _)⟩

lemma Tier.lower (hf : Tier K ρ n a f) (ha : b ≤ a) : Tier K ρ n b f := by
  induction n generalizing f with
  | zero =>
    obtain ⟨i,hi⟩ := hf.2
    exact ⟨hf.1,i,hi.lower ha⟩
  | succ _ ih => exact ⟨ih hf.1,fun o => ih (hf.2 o)⟩

lemma Tier.add (hf : Tier K ρ n a f) (hg : Tier K ρ n a g) (hr : Size K 0 (fixed ρ)) :
    Tier K ρ n a (f+g) := by
  induction n generalizing f g with
  | zero => exact ⟨hf.1.add hg.1,hf.2.add hg.2 hr⟩
  | succ _ ih => exact ⟨ih hf.1 hg.1, fun o => (ih (hf.2 o) (hg.2 o)).congr
      (act_add hf.smooth hg.smooth o).symm⟩

lemma Tier.mul (hf : Tier K ρ n a f) (hg : Tier K ρ n b g) (hr : Size K 0 (fixed ρ)) :
    Tier K ρ n (a+b) (f*g) := by
  induction n generalizing f g with
  | zero => exact ⟨hf.1.mul hg.1,hf.2.mul hg.2⟩
  | succ _ ih =>
    exact ⟨ih hf.1 hg.1, fun o => ((ih (hf.2 o) hg.1).add (ih hf.1 (hg.2 o)) hr).congr
      (act_mul hf.smooth hg.smooth o).symm⟩

lemma of_stage (hf : Stage K 0 n a f) : Tier K ρ n a f := by
  induction n generalizing f with
  | zero => exact ⟨hf.1,0,by rw [pow_zero,one_mul]; exact hf.2⟩
  | succ _ ih =>
    refine ⟨ih hf.1,fun o => ih ?_⟩
    have hh := hf.2 o
    cases o <;> simpa only [cost,sub_zero] using hh

lemma of_est (hf : Est K 0 a f) : Slow K ρ a f := fun n => of_stage (hf n)



lemma Slow.smooth (hf : Slow K ρ a f) : Nice K f := (hf 0).1

lemma Slow.weak (hf : Slow K ρ a f) : Weak K ρ a f := (hf 0).2

lemma Slow.act (hf : Slow K ρ a f) (o : Option (Fin N)) : Slow K ρ a (actD o f) :=
  fun n => (hf (n+1)).2 o

lemma Slow.congr (hf : Slow K ρ a f) (he : RefBuild.Near K f g) : Slow K ρ a g :=
  fun n => (hf n).congr he

lemma Slow.lower (hf : Slow K ρ a f) (ha : b ≤ a) : Slow K ρ b f :=
  fun n => (hf n).lower ha

lemma Slow.add (hf : Slow K ρ a f) (hg : Slow K ρ a g) (hr : Size K 0 (fixed ρ)) :
    Slow K ρ a (f+g) := fun n => (hf n).add (hg n) hr

lemma Slow.mul (hf : Slow K ρ a f) (hg : Slow K ρ b g) (hr : Size K 0 (fixed ρ)) :
    Slow K ρ (a+b) (f*g) := fun n => (hf n).mul (hg n) hr

lemma Slow.times (hf : Slow K ρ a f) (hg : Slow K ρ b g) (hr : Size K 0 (fixed ρ))
    (he : c ≤ a+b) : Slow K ρ c (f*g) := (hf.mul hg hr).lower he

lemma Slow.neg (hf : Slow K ρ a f) (hr : Size K 0 (fixed ρ)) : Slow K ρ a (-f) := by
  have h := (of_est (const_est K 0 (-1))).times hf hr (le_of_eq (zero_add _).symm)
  rw [show (fun _ _ => (-1:ℝ)) * f = -f by ext; simp] at h
  exact h

lemma Slow.sub (hf : Slow K ρ a f) (hg : Slow K ρ a g) (hr : Size K 0 (fixed ρ)) :
    Slow K ρ a (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add (hg.neg hr) hr


end Corner.PulseScale
