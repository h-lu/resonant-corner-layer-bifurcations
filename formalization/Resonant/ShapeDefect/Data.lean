module
public import Resonant.ShapeMetric.Operator

@[expose] public noncomputable section
namespace Corner.ShapeDefect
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
open ShapeTaylor
open ShapeMetric (radial_curvature radial_linear radial_second curvature linear second)
variable {l : ℕ}

def qterm (P : Revolution) (j : ℕ) : Profile :=
  fun p s => s^(j+1) * pull P (P.qjet (j+1)) p.1 p.2 / (j+1).factorial

def pterm (P : Revolution) (j : ℕ) : Profile :=
  fun p s => s^j * pull P (P.pjet j) p.1 p.2 / j.factorial

lemma source (ho : IsOpen K) (ha : SmoothPeriodic K A) (j : ℕ) :
    Growing K j (fun p s => s^j * A p.1 p.2 / j.factorial) := by
  have hu := ((Growing.monomial ho j).mul (Growing.fixed ha) ho).scale_by ho
    (j.factorial:ℝ)⁻¹
  rw [add_zero] at hu
  exact hu.congr ho (fun p _ s => (inv_mul_eq_div _ _).symm)

lemma q_order (hf : TorusFamily P) (k : ℕ) : Orderly P.I 1 (trunc k (qterm P)) := by
  apply trunc_order hf.1
  intro i _
  have h := source hf.1 (jets hf (i+1)).1 (i+1)
  rw [Nat.cast_succ,add_comm] at h
  exact h

lemma p_order (hf : TorusFamily P) (k : ℕ) : Orderly P.I 0 (trunc k (pterm P)) := by
  apply trunc_order hf.1
  intro i _
  rw [zero_add]
  exact source hf.1 (jets hf i).2 i

lemma q_sum (P : Revolution) (k : ℕ) (ρ s x h : ℝ) :
    (∑ i ∈ Finset.range k, h^i * s^(i+1) * P.qjet (i+1) ρ (inverse P ρ x) / (i+1).factorial) =
      trunc k (qterm P) (ρ,x) s h := by
  rw [trunc_at]
  apply Finset.sum_congr rfl
  intro i _
  simp only [qterm,ShapeAngle.pull,Function.comp_apply]
  ring

lemma p_sum (P : Revolution) (k : ℕ) (ρ s x h : ℝ) :
    (∑ i ∈ Finset.range k, (h*s)^i * P.pjet i ρ (inverse P ρ x) / i.factorial) =
      trunc k (pterm P) (ρ,x) s h := by
  rw [trunc_at]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pterm,ShapeAngle.pull,Function.comp_apply,mul_pow]
  ring

end Corner.ShapeDefect
