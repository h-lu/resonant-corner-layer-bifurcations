module
public import Resonant.Pulse.Cube
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}

def left (p : Pulses N) (i : ℕ) : Field N := (p.H i*p.S i) • p.e i
def right (p : Pulses N) (i : ℕ) : Field N := (p.H i*p.nu i) • p.f i

lemma split (p : Pulses N) (u : Controls) (i : ℕ) :
    p.term u i = (u i).1 • left p i + (u i).2 • right p i := by
  funext x
  simp only [Pulses.term,left,right,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

def peak (k : ℕ) (f : Field N) := sSup (range fun x => ‖iteratedFDeriv ℝ k f x‖)

structure TestField (f : Field N) : Prop where
  reg : ContDiff ℝ ∞ f
  supp : HasCompactSupport f

lemma TestField.smul (hf : TestField f) (c : ℝ) : TestField (c • f) :=
  ⟨contDiff_const.smul hf.reg,hf.supp.smul_left⟩

lemma peak_bound (hf : TestField f) (k : ℕ) (x : E N) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ peak k f := by
  obtain ⟨C,hC⟩ := (hf.supp.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
    (hf.reg.continuous_iteratedFDeriv (by simp))
  exact le_csSup ⟨C,by rintro _ ⟨y,rfl⟩; exact hC _⟩ (mem_range_self _)

lemma peak_pos (hf : TestField f) (k : ℕ) : 0 ≤ peak k f :=
  (norm_nonneg _).trans (peak_bound hf k 0)

lemma peak_le (hb : ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ b) : peak k f ≤ b :=
  csSup_le (range_nonempty _) (by rintro _ ⟨x,rfl⟩; exact hb _)

def weight (p : Pulses N) (k i : ℕ) := peak k (left p i) + peak k (right p i)

structure Terms (p : Pulses N) : Prop where
  one : ∀ i, TestField (left p i)
  two : ∀ i, TestField (right p i)
  bound : ∀ k, Summable (weight p k)

namespace Terms
variable (q : Terms p)
include q

lemma reg (u : Controls) (i : ℕ) : ContDiff ℝ ∞ (p.term u i) := by
  rw [split]
  exact ((q.one i).smul _).reg.add ((q.two i).smul _).reg

lemma jet (u : Controls) (k i : ℕ) (x : E N) :
    iteratedFDeriv ℝ k (p.term u i) x =
      (u i).1 • iteratedFDeriv ℝ k (left p i) x + (u i).2 • iteratedFDeriv ℝ k (right p i) x := by
  rw [split,iteratedFDeriv_add_apply (((q.one i).smul _).reg.contDiffAt.of_le (by simp))
    (((q.two i).smul _).reg.contDiffAt.of_le (by simp)),
    iteratedFDeriv_const_smul_apply ((q.one i).reg.contDiffAt.of_le (by simp)),
    iteratedFDeriv_const_smul_apply ((q.two i).reg.contDiffAt.of_le (by simp))]

lemma estimate (k i : ℕ) (x : E N) (hu : Box u) :
    ‖iteratedFDeriv ℝ k (p.term u i) x‖ ≤ weight p k i := by
  rw [q.jet u]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hu i).1).trans
    (peak_bound (q.one i) _ _)) ((mul_le_of_le_one_left (norm_nonneg _) (hu i).2).trans
      (peak_bound (q.two i) _ _))

end Terms

end Corner.Annulus
