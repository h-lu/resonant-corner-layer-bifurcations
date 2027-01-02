module
public import Resonant.Reference.Action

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

def Size (K : Set (E N)) (a : ℝ) (f : Family N) :=
  ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, |f h x| ≤ C * h^a

/-- Uniform estimates for all words of length at most n.
The logarithmic derivative has cost zero. -/
def Stage (K : Set (E N)) (L : ℝ) : ℕ → ℝ → Family N → Prop
  | 0, a, f => Nice K f ∧ Size K a f
  | n+1, a, f => Stage K L n a f ∧
      ∀ o, Stage K L n (a-cost L o) (actD o f)

def Est (K : Set (E N)) (L a : ℝ) (f : Family N) := ∀ n, Stage K L n a f

lemma Size.lower (hf : Size K a f) (ha : b ≤ a) : Size K b f := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [hf,small] with h hf hh x hx
  exact (hf _ hx).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2.le ha) hC.le)

lemma Size.add (hf : Size K a f) (hg : Size K a g) : Size K a (f+g) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [hf,hg] with h hf hg x hx
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add (hf x hx) (hg x hx))

lemma Size.mul (hf : Size K a f) (hg : Size K b g) : Size K (a+b) (f*g) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C*D,mul_pos hC hD,?_⟩
  filter_upwards [hf,hg,small] with h hf hg hh x hx
  simp only [Pi.mul_apply,abs_mul,Real.rpow_add hh.1,mul_mul_mul_comm C D]
  exact mul_le_mul (hf _ hx) (hg _ hx) (abs_nonneg _) ((abs_nonneg _).trans (hf _ hx))

lemma Stage.smooth (hf : Stage K L k a f) : Nice K f := by
  induction k with
  | zero => exact hf.1
  | succ _ ih => exact ih hf.1

lemma Stage.congr (hf : Stage K L k a f) (he : Near K f g) : Stage K L k a g := by
  induction k generalizing a f g with
  | zero =>
    obtain ⟨C,hC,hf'⟩ := hf.2
    refine ⟨hf.1.congr he,C,hC,?_⟩
    filter_upwards [he,hf'] with h he hf' x hx
    rw [show g h x = f h x from (he _ hx).eq_of_nhds.symm]
    exact hf' _ hx
  | succ _ ih => exact ⟨ih hf.1 he, fun o => ih (hf.2 o) (he.act _)⟩

lemma Near.symm (he : Near K f g) : Near K g f :=
  he.mono fun _ hh _ hx => (hh _ hx).symm

lemma Stage.lower (hf : Stage K L k a f) (ha : b ≤ a) (hl : L ≤ M) :
    Stage K M k b f := by
  induction k generalizing a b f with
  | zero => exact ⟨hf.1,hf.2.lower ha⟩
  | succ k ih =>
    refine ⟨ih hf.1 ha,fun o => ih (hf.2 o) (sub_le_sub ha ?_)⟩
    cases o
    · exact le_rfl
    · exact hl

lemma Stage.add (hf : Stage K L k a f) (hg : Stage K L k a g) :
    Stage K L k a (f+g) := by
  induction k generalizing a f g with
  | zero => exact ⟨hf.1.add hg.1,hf.2.add hg.2⟩
  | succ k ih => exact ⟨ih hf.1 hg.1, fun o => (ih (hf.2 o) (hg.2 o)).congr
      (act_add hf.smooth hg.smooth o).symm⟩

lemma Stage.mul (hf : Stage K L k a f) (hg : Stage K L k b g) :
    Stage K L k (a+b) (f*g) := by
  induction k generalizing a b f g with
  | zero => exact ⟨hf.1.mul hg.1,hf.2.mul hg.2⟩
  | succ k ih =>
    refine ⟨ih hf.1 hg.1,fun o => Stage.congr ?_ (act_mul hf.smooth hg.smooth o).symm⟩
    exact ((ih (hf.2 o) hg.1).lower (by linarith) le_rfl).add
      ((ih hf.1 (hg.2 o)).lower (by linarith) le_rfl)

lemma Est.smooth (hf : Est K L a f) : Nice K f := (hf 0).1
lemma Est.size (hf : Est K L a f) : Size K a f := (hf 0).2
lemma Est.congr (hf : Est K L a f) (he : Near K f g) : Est K L a g :=
  fun k => (hf k).congr he

lemma Est.lower (hf : Est K L a f) (ha : b ≤ a) : Est K L b f :=
  fun k => (hf k).lower ha le_rfl

lemma Est.loss (hf : Est K L a f) (hl : L ≤ M) : Est K M a f :=
  fun k => (hf k).lower le_rfl hl

lemma Est.add (hf : Est K L a f) (hg : Est K L a g) : Est K L a (f+g) :=
  fun k => (hf k).add (hg k)

lemma Est.mul (hf : Est K L a f) (hg : Est K L b g) : Est K L (a+b) (f*g) :=
  fun k => (hf k).mul (hg k)

lemma Est.act (hf : Est K L a f) (o : Option (Fin N)) :
    Est K L (a-cost L o) (actD o f) := fun k => (hf (k+1)).2 o

lemma Est.logs (hf : Est K L a f) (i : ℕ) : Est K L a (RefBuild.logs i f) := by
  induction i generalizing f with
  | zero => rwa [logs_zero]
  | succ i ih =>
    have ht := hf.act none
    rw [cost, sub_zero] at ht
    exact (ih ht).congr (hf.smooth.logs_succ i).symm

end Corner.RefBuild
