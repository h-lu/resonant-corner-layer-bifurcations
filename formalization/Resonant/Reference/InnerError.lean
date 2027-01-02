module
public import Resonant.Reference.Observe
public import Resonant.Reference.Recenter
public import Resonant.Reference.LiftBound

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y e : E N} {r h s t σ a b : ℝ} {i j k l n : ℕ}
variable {m : Mode} {F G : TraceFn N} {w u : ℝ → Line} {o : Letter N} {z : Coord N}
open NormalODE Outside Physical
variable {T : Collar d} {v : Normal} {W : Coeff N} {D : Set (E N)}
    {f g : Family N} {χ : Line} {P Q : E N × ℝ → Line} {p q : ℤ} {c : ℝ}

def innerRate (l : ℕ) := (fun (h _ : ℝ) => h^(l+1)) * orderWeight (l+2)

def highTerms (T : Collar d) (W : Coeff N) (l k : ℕ) : TraceFn N :=
  powerT (l+1) * readP .fast (carry T W l) +
    ∑ i ∈ Finset.Ico (l+1) (k+1), powerT i * readP .fast (via T (W i))

def divTail (d : Data N) (T : Collar d) (W : Coeff N) (f : Family N) (k : ℕ) :=
  hpwr (-1) * (f - inside d T.ρ W k)

def fastError (d : Data N) (T : Collar d) (W : Coeff N) (f : Family N) (l k : ℕ) :
    TraceFn N := fun z => 2 *
  (observe d .fast (divTail d T W f k) z + highTerms T W l k z)

lemma rate_formula (l : ℕ) (h s : ℝ) :
    innerRate l h s = h^(l+1) * (1+|s|)^(l+2) := by
  simp only [innerRate,Pi.mul_apply,orderWeight,
    show (l:ℤ)+2 = ((l+2:ℕ):ℤ) by omega,zpow_natCast]

lemma inner_enlarge (d : Data N) (hi : l+1 ≤ i) :
    smaller d .fast ((fun (h _ : ℝ) => h^i) * orderWeight (l+2)) (innerRate l) := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [small] with h hh s _
  simp only [innerRate,Pi.mul_apply,abs_mul,abs_pow,one_mul,abs_of_pos hh.1]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hh.1.le hh.2.le hi) (abs_nonneg _)

lemma inner_enlarge' (d : Data N) (l : ℕ) :
    smaller d .fast (fun (h _ : ℝ) => h^(l+1)) (innerRate l) := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards with h s _
  rw [rate_formula,abs_mul,one_mul]
  exact le_mul_of_one_le_right (abs_nonneg _)
    ((one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))).trans (le_abs_self _))

lemma Tube.highTerms (hw : Tube v d D T W) (hd : Geometry d) (l k n : ℕ) :
    Run d .fast (innerRate l) n (RefBuild.highTerms T W l k) := by
  refine ((run_power d .fast n (l+1)).mul (run_fast hd (hw.carry hd l) n)).add (run_sum ?_)
  intro i hi
  have hp := (via_both hd (hw.bound i)).mono
    (n := (l:ℤ)+2) ((index_bound i).trans (by omega))
  exact ((run_power d .fast n i).mul (run_fast hd hp n)).relax
    (inner_enlarge d (Finset.mem_Ico.mp hi).1)

lemma Preliminary.fastError (hf : Preliminary d T W f) (hd : Geometry d)
    (hw : Tube v d D T W) (l n : ℕ) :
    Run d .fast (innerRate l) n (RefBuild.fastError d T W f l (l+2*n)) := by
  have hh := (hpwr_est (band d) expo (-1)).mul (hf.inner (l+2*n))
  have hg := hh.observe_pow (n := n) (i := l+1) hd .fast (by
    unfold expo
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ((hg.relax (inner_enlarge' d l)).add (hw.highTerms hd l _ n)).scale 2

end Corner.RefBuild
