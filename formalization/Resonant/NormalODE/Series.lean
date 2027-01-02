module
public import Resonant.NormalODE.Power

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


/-- Coefficients are indexed independently on each of the two ends. -/
abbrev Series (X : Type) := ℝ → ℕ → X → ℝ

def Regular (O : Set X) (a : Series X) :=
  ∀ σ, Side σ → ∀ k, ∀ x ∈ O, ContDiffAt ℝ ∞ (a σ k) x

def mono (σ : ℝ) (m : ℤ) (a : Series X) (k : ℕ) :=
  coeff (a σ k) * (fun _ : X => cap σ (m-k))

def part (σ : ℝ) (m : ℤ) (a : Series X) (l : ℕ) :=
  ∑ k ∈ Finset.range l, mono σ m a k

def poly (m : ℤ) (a : Series X) (l : ℕ) :=
  part 1 m a l + part (-1) m a l

def ExpansionAt (O : Set X) (m : ℤ) (a : Series X) (F : X → Line) :=
  Regular O a ∧ ∀ l : ℕ, Both O (m-l) (F - poly m a l)

variable {a b : Series X}

lemma Side.neg (h : Side σ) : Side (-σ) := by rcases h with rfl|rfl <;> simp [Side]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma poly_side (hσ : Side σ) (m : ℤ) (a : Series X) (l : ℕ) :
    poly m a l = part σ m a l + part (-σ) m a l := by
  rcases hσ with rfl|rfl
  · rw [poly,neg_neg,add_comm]
  · rfl

lemma Regular.term (ha : Regular O a) (ho : IsOpen O) (hσ : Side σ) (m : ℤ) (k : ℕ) :
    Symbol O σ (m-k) (mono σ m a k) :=
  (cap_symbol O hσ _).by_coeff (ha _ hσ k) ho

lemma Regular.other (ha : Regular O a) (ho : IsOpen O) (hσ : Side σ) (m n : ℤ) (k : ℕ) :
    Symbol O σ n (mono (-σ) m a k) := by
  apply (Symbol.zero O σ n).agree ho hσ (ha.term ho hσ.neg m k).reg
  filter_upwards [cap_vanish O hσ (m-k)] with t ht x hx
  simp only [mono,Pi.mul_apply,← ht x hx,Pi.zero_apply,mul_zero]

lemma Regular.block (ha : Regular O a) (ho : IsOpen O) (hσ : Side σ)
    {I : Finset ℕ} (hI : ∀ k ∈ I, l ≤ k) (m : ℤ) :
    Symbol O σ (m-l) ((∑ k ∈ I, mono σ m a k) + (∑ k ∈ I, mono (-σ) m a k)) := by
  exact (Symbol.sum ho fun k hk => (ha.term ho hσ m k).mono (by have := hI k hk; omega)).plus
    (Symbol.sum ho fun k _ => ha.other ho hσ _ _ k) ho

lemma Regular.poly_symbol (ha : Regular O a) (ho : IsOpen O) (m : ℤ) (l : ℕ) :
    Both O m (NormalODE.poly m a l) := by
  intro σ hσ
  rw [poly_side hσ,part,part]
  simpa using ha.block ho hσ (l := 0) (I := Finset.range l) (fun _ _ => Nat.zero_le _) m

lemma Regular.trim (ha : Regular O a) (ho : IsOpen O) (m : ℤ) (hl : l ≤ k) :
    Both O (m-l) (poly m a k - poly m a l) := by
  intro σ hσ
  rw [poly_side hσ,poly_side hσ,add_sub_add_comm]
  simp only [part,← Finset.sum_Ico_eq_sub _ hl]
  exact ha.block ho hσ (fun _ hi => (Finset.mem_Ico.mp hi).1) _

lemma ExpansionAt.symbol (h : ExpansionAt O m a F) : Both O m F := by
  simpa [poly,part] using h.2 0

lemma Both.reg (h : Both O m F) : Reg O F := (h 1 (Or.inr rfl)).reg

lemma Both.mono (h : Both O m F) (hm : m ≤ n) : Both O n F :=
  fun σ hσ => (h σ hσ).mono hm

lemma Both.plus (h : Both O m F) (g : Both O m G) (ho : IsOpen O) : Both O m (F+G) :=
  fun σ hσ => (h σ hσ).plus (g σ hσ) ho

lemma Both.minus (h : Both O m F) (g : Both O m G) (ho : IsOpen O) : Both O m (F-G) :=
  fun σ hσ => (h σ hσ).minus (g σ hσ) ho

lemma Both.by_coeff (h : Both O m F) (hp : ∀ x ∈ O, ContDiffAt ℝ ∞ p x)
    (ho : IsOpen O) : Both O m (coeff p * F) :=
  fun σ hσ => (h σ hσ).by_coeff hp ho

lemma Both.dilate (h : Both O m F) (ho : IsOpen O) (hp : Positive O p) :
    Both O m (stretch F p) := fun σ hσ => (h σ hσ).dilate ho hp hσ

lemma Both.line (h : Both O m F) (j : ℕ) : Both O (m-j) (rd F j) :=
  fun σ hσ => (h σ hσ).line j

lemma Both.dir (h : Both O m F) (ho : IsOpen O) (e : X) : Both O m (pd F e) :=
  fun σ hσ => (h σ hσ).dir ho e

lemma Both.mul (h : Both O m F) (g : Both O n G) (ho : IsOpen O) : Both O (m+n) (F*G) :=
  fun σ hσ => (h σ hσ).mul (g σ hσ) ho

end Corner.NormalODE
