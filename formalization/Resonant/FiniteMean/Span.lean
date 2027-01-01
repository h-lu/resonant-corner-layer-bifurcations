module
public import Resonant.Annulus.Adjust
public import Resonant.Reference.Flat
@[expose] public noncomputable section
namespace Corner.FiniteMean
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open RefBuild Physical Annulus
variable {N : ℕ} {d : Data N} {D K O A : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k l J : ℕ} {a b c ρ r s t h C L γ ε P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}
  {F G : Controls → Family N} {R S : Controls → ℝ}

def CoeffBound (R : Controls → ℝ) := ∃ a > 0, SquareBound R a

lemma move_zero (u w : Controls) : move u w 0 = u := by simp [move]

lemma CoeffBound.mul (hR : CoeffBound R) (hS : CoeffBound S) : CoeffBound (R*S) := by
  obtain ⟨a,ha,hA⟩ := hR
  obtain ⟨b,hb,hB⟩ := hS
  refine ⟨a*b+a*b,by positivity,fun u hu => ?_⟩
  have h₁ := (hA u hu).1
  have h₂ := (hB u hu).1
  refine ⟨?_,fun w hw => ?_⟩
  · rw [Pi.mul_apply,abs_mul]
    exact (mul_le_mul h₁ h₂ (abs_nonneg _) ha.le).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨hd,he⟩ := (hA u hu).2 w hw
  obtain ⟨hd',he'⟩ := (hB u hu).2 w hw
  refine ⟨hd.mul hd',?_⟩
  change |deriv ((fun t => R (move u w t)) * fun t => S (move u w t)) 0| ≤ _
  rw [(hd.hasDerivAt.mul hd'.hasDerivAt).deriv]
  simp only [move_zero]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul he h₂ (abs_nonneg _) ha.le)
    (mul_le_mul h₁ he' (abs_nonneg _) ha.le)

lemma coeff_one : CoeffBound 1 := by
  refine ⟨1,one_pos,fun u _ => ⟨by simp,fun w _ => ?_⟩⟩
  exact ⟨differentiableAt_const _,by simp⟩

lemma coeff_coord (j : ℕ) :
    CoeffBound (fun u => (u j).1) ∧ CoeffBound (fun u => (u j).2) := by
  have h (x y : ℝ) (hy : |y| ≤ 1) :
      DifferentiableAt ℝ (fun t => x + t*y) 0 ∧ |deriv (fun t => x + t*y) 0| ≤ 1 := by
    have he := ((hasDerivAt_id' (0:ℝ)).mul_const y).const_add x
    exact ⟨he.differentiableAt,by rw [he.deriv,one_mul]; exact hy⟩
  exact ⟨⟨1,one_pos,fun u hu => ⟨(hu j).1,fun w hw => h _ _ (hw j).1⟩⟩,
    ⟨1,one_pos,fun u hu => ⟨(hu j).2,fun w hw => h _ _ (hw j).2⟩⟩⟩

/-- Spatial and time germs agree for all controls on one neighbourhood. -/
def Agree (K : Set (E N)) (F G : Controls → Family N) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, ∀ᶠ z in 𝓝 (h,x), ∀ u, F u z.1 z.2 = G u z.1 z.2

def atom (R : Controls → ℝ) (U : Family N) : Controls → Family N := fun u => R u • U

/-- Finite sums with a scalar coefficient depending on the controls.
Each spatial derivative has zero loss away from the surface. -/
inductive Bound (K : Set (E N)) (a : ℝ) : (Controls → Family N) → Prop
  | term {R : Controls → ℝ} {U : Family N} (hR : CoeffBound R) (hf : Est K 0 a U) : Bound K a (atom R U)
  | add {F G : Controls → Family N} : Bound K a F → Bound K a G → Bound K a (F+G)
  | congr {F G : Controls → Family N} : Bound K a F → Agree K F G → Bound K a G

lemma Bound.const (hf : Est K 0 a U) : Bound K a (fun _ => U) := by
  have he : atom 1 U = (fun _ => U) := by funext u; simp [atom]
  rw [← he]
  exact Bound.term coeff_one hf

lemma Bound.zero (K : Set (E N)) (a : ℝ) : Bound K a 0 := Bound.const (zero_est K 0 a)

lemma Bound.lower (hf : Bound K a F) (hb : b ≤ a) : Bound K b F := by
  induction hf with
  | term hr hu => exact .term hr (hu.lower hb)
  | add _ _ ih ig => exact .add ih ig
  | congr _ he ih => exact .congr ih he


end Corner.FiniteMean
