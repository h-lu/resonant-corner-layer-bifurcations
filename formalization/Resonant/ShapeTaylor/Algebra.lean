module
public import Resonant.ShapeODE.Estimate

@[expose] public noncomputable section
namespace Corner.ShapeTaylor
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE
variable {E₀ E₁ E₂ : Plane → ℝ → Line} {A : ℝ → Line} {I : Set ℝ} {S : ℕ → Profile}

abbrev Path := Plane → ℝ → Line

def jet (E : Path) (k : ℕ) : Profile := fun p s => iteratedDeriv k (E p s) 0

structure Orderly (K : Set ℝ) (m : ℤ) (E : Path) : Prop where
  reg : ∀ p ∈ Sector K, ∀ s, ContDiffAt ℝ ∞ (E p s) 0
  bound : ∀ i : ℕ, Growing K (m+i) (jet E i)

lemma Orderly.mono (he : Orderly K m₀ E₀) (hh : m₀ ≤ m₁) : Orderly K m₁ E₀ :=
  ⟨he.reg,fun i => (he.bound i).mono (by omega)⟩

lemma Orderly.add (he : Orderly K m₀ E₀) (hg : Orderly K m₀ E₁) (ho : IsOpen K) :
    Orderly K m₀ (E₀+E₁) := by
  refine ⟨fun p hp s => (he.reg p hp s).add (hg.reg p hp s),fun i => ?_⟩
  apply ((he.bound i).add (hg.bound i) ho).congr ho
  intro p hp s
  exact iteratedDeriv_add ((he.reg p hp s).of_le (by simp)) ((hg.reg p hp s).of_le (by simp))

lemma Orderly.sub (he : Orderly K m₀ E₀) (hg : Orderly K m₀ E₁) (ho : IsOpen K) :
    Orderly K m₀ (E₀-E₁) := by
  refine ⟨fun p hp s => (he.reg p hp s).sub (hg.reg p hp s),fun i => ?_⟩
  apply ((he.bound i).sub (hg.bound i) ho).congr ho
  intro p hp s
  exact iteratedDeriv_sub ((he.reg p hp s).of_le (by simp)) ((hg.reg p hp s).of_le (by simp))

lemma Orderly.mul (he : Orderly K m₀ E₀) (hg : Orderly K m₁ E₁) (ho : IsOpen K) :
    Orderly K (m₀+m₁) (E₀*E₁) := by
  refine ⟨fun p hp s => (he.reg p hp s).mul (hg.reg p hp s),fun i => ?_⟩
  let u : ℕ → Profile := fun k p s => (i.choose k:ℝ) * (jet E₀ k * jet E₁ (i-k)) p s
  have hu (k : ℕ) (hk : k ∈ Finset.range (i+1)) : Growing K (m₀+m₁+i) (u k) := by
    have h := Finset.mem_range.mp hk
    exact (((he.bound k).mul (hg.bound (i-k)) ho).scale_by ho _).mono (by omega)
  refine (Growing.sum ho hu).congr ho fun p hp s => ?_
  rw [jet,Pi.mul_apply,Pi.mul_apply,iteratedDeriv_mul ((he.reg p hp s).of_le (by simp))
    ((hg.reg p hp s).of_le (by simp))]
  simp only [u,jet,Pi.mul_apply,mul_assoc,Finset.sum_apply]

lemma Orderly.sum {ι : Type} {S : Finset ι} {f : ι → Path} (ho : IsOpen K)
    (hh : ∀ i ∈ S, Orderly K m₀ (f i)) : Orderly K m₀ (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨fun _ _ _ => contDiffAt_const,fun i => ?_⟩
    exact (Growing.zero _ _).congr ho fun p _ s => by simp [jet]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hh i (Finset.mem_insert_self ..)).add
      (ih fun _ hx => hh _ (Finset.mem_insert_of_mem hx)) ho

end Corner.ShapeTaylor
