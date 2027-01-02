module
public import Resonant.ShapeTail.Series

@[expose] public noncomputable section
namespace Corner.ShapeTail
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
open ShapeODE ShapeDefect Sample Gauge
variable {S : ℕ → Profile} {θ : Line} {α : ℕ → ℝ} {z : ℝ}
  {ι : Type} {I : Set ℝ}
open ShapeCut ShapeSum
variable {k J : ℕ} {q : ShapeCut.Box}

lemma geometric (m : ℕ) :
    (∑ i ∈ Finset.range m, (1/2:ℝ)^(i+1)) ≤ 1 := by
  simp only [pow_succ,← Finset.sum_mul]
  linarith [sum_geometric_two_le m]

lemma decrease (hh : h ∈ Ioc (0:ℝ) 1) (n i : ℕ) :
    (1/2:ℝ)^(n+i+1)*h^(half (n+i)) ≤ (1/2:ℝ)^(i+1)*h^(half n) := by
  have hp := hh.1
  refine mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 ?_) (by positivity) (by positivity)
  simp only [half,Nat.cast_add]
  linarith [Nat.cast_nonneg (α := ℝ) i]

theorem estimate (h₀ : Selection P K S θ α) (hs : Profiles v P S)
    (hf : TorusFamily P) (hk : K ⊆ P.I) (hr : ρ ∈ K) (hh : h ∈ Ioc (0:ℝ) 1)
    (hz : |z| ≤ 8*Rlog h) (x : ℝ) (n : ℕ) :
    ContDiffAt ℝ ∞ (tail P S θ α ρ h n) (0,0,z,x) ∧
    ∀ k ≤ n+1, ‖iteratedFDeriv ℝ k (tail P S θ α ρ h n) (0,0,z,x)‖ ≤ h^(half n) := by
  obtain ⟨m,he⟩ := finite_tail h₀.toChosen hh.1 ρ z x n
  have ht := term_smooth h₀.toChosen hs hf (hk hr) h z x
  refine ⟨(ContDiffAt.sum fun i _ => ht (n+i)).congr_of_eventuallyEq he,fun k hkn => ?_⟩
  have heq : (fun q => ∑ i ∈ Finset.range m, term P S θ α ρ h (n+i) q) =
      ∑ i ∈ Finset.range m, term P S θ α ρ h (n+i) := by
    ext q
    rw [Finset.sum_apply]
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds,heq,iteratedFDeriv_sum_apply
    (fun i _ => (ht (n+i)).of_le (by simp))]
  apply le_trans (norm_sum_le ..)
  have hp := hh.1
  calc
    _ ≤ ∑ i ∈ Finset.range m, (1/2:ℝ)^(i+1)*h^(half n) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact (h₀.wide (n+i) ρ hr h hh.1 z hz x k (by omega)).trans (decrease hh n i)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (by positivity) (geometric m)

end Corner.ShapeTail
