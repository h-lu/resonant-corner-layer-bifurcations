module
public import Resonant.Slow.Defect

@[expose] public noncomputable section
namespace Corner.Slow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Physical Outside NormalODE RefBuild
variable {N : ℕ} {d : Data N} {D K O S : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {T : Collar d} {i k n j : ℕ} {m : ℤ}
  {W Y : Coeff N} {F G Z₀ : E N → Line} {M : Annulus.Frame d D ρ}
variable {B Z₁ : Coeff N}

/-- A bound at all normalized scales, with the spatial domain allowed to depend on h. -/
def Uniform (S : ℝ → Set (E N)) (n : ℕ) (U : Family N) :=
  ∃ C > 0, ∀ h ∈ Ioc (0:ℝ) 1, ∀ x ∈ S h, |U h x| ≤ C*h^n

namespace Uniform
variable {R : ℝ → Set (E N)} {ι : Type}

lemma zero (R : ℝ → Set (E N)) (n : ℕ) : Uniform R n 0 :=
  ⟨1,one_pos,fun _ hh _ _ => by simp [pow_nonneg hh.1.le]⟩

lemma const (R : ℝ → Set (E N)) (b : ℝ) :
    Uniform R 0 (fun _ _ => b) :=
  ⟨|b|+1,by positivity,fun _ _ _ _ => by simp⟩

lemma add (hf : Uniform R n U) (hg : Uniform R n V) :
    Uniform R n (fun h x => U h x + V h x) := by
  obtain ⟨C,hC,h₁⟩ := hf
  obtain ⟨B,hB,h₂⟩ := hg
  refine ⟨C+B,by positivity,fun h hh x hx => ?_⟩
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add (h₁ h hh x hx) (h₂ h hh x hx))

lemma sub (hf : Uniform R n U) (hg : Uniform R n V) :
    Uniform R n (fun h x => U h x - V h x) := by
  obtain ⟨C,hC,h₁⟩ := hf
  obtain ⟨B,hB,h₂⟩ := hg
  refine ⟨C+B,by positivity,fun h hh x hx => ?_⟩
  rw [add_mul]
  exact (abs_sub ..).trans (add_le_add (h₁ h hh x hx) (h₂ h hh x hx))

lemma factor (hf : Uniform R 0 U) (hg : Uniform R n V) :
    Uniform R n (fun h x => U h x * V h x) := by
  obtain ⟨C,hC,h₁⟩ := hf
  obtain ⟨B,hB,h₂⟩ := hg
  refine ⟨C*B,by positivity,fun h hh x hx => ?_⟩
  simp only [abs_mul,mul_assoc]
  exact mul_le_mul (by simpa using h₁ h hh x hx) (h₂ h hh x hx) (abs_nonneg _) hC.le

lemma power (hf : Uniform R n U) (k : ℕ) :
    Uniform R n (fun h x => h^k * U h x) := by
  obtain ⟨C,hC,h₁⟩ := hf
  refine ⟨C,hC,fun h hh x hx => ?_⟩
  dsimp only
  rw [abs_mul,abs_of_nonneg (pow_nonneg hh.1.le _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hh.1.le hh.2)).trans (h₁ h hh x hx)

lemma sum {I : Finset ι} {f : ι → Family N} (hf : ∀ i ∈ I, Uniform R n (f i)) :
    Uniform R n (fun h x => ∑ i ∈ I, f i h x) := by
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero R n
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih fun j hj =>
      hf _ (Finset.mem_insert_of_mem hj))

lemma trunc {A : ℕ → Family N} (hf : ∀ i, Uniform R n (A i)) (k : ℕ) :
    Uniform R n (fun h x => RefBuild.trunc k h (fun i => A i h x)) :=
  sum (f := fun i h x => h^i*A i h x) fun i _ => (hf i).power i

end Uniform

lemma Rapid.uniform (hf : Rapid (region T) K F) (q : Patch d D T K) :
    Uniform (fun _ => univ) 0 (fun h => sample T.ρ h F) := by
  obtain ⟨C,hC,hb⟩ := hf.bound q
  exact ⟨C,hC,fun _ _ _ _ => by rw [pow_zero,mul_one]; exact hb ..⟩

lemma Rapid.outside (hf : Rapid (region T) K F) (q : Patch d D T K) (n : ℕ) :
    Uniform (fun h => (Locality.coreTube d D h)ᶜ) n (fun h => sample T.ρ h F) := by
  obtain ⟨C,hC,hb⟩ := hf.tail q n
  exact ⟨C,hC,fun _ hh _ hx => hb _ hh.1 _ hx⟩


end Corner.Slow
