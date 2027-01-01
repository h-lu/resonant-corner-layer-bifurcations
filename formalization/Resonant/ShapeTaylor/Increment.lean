module
public import Resonant.ShapeTaylor.Powers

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

lemma extract (j : ℕ) (hf : ContDiffAt ℝ ∞ f 0) :
    iteratedDeriv j (fun h : ℝ => h^j * f h) 0 = j.factorial * f 0 := by
  change iteratedDeriv j ((fun h : ℝ => h^j)*f) 0 = _
  rw [iteratedDeriv_mul ((show ContDiffAt ℝ j (fun h : ℝ => h) 0 from contDiffAt_id).pow _) (hf.of_le (by simp)),
    Finset.sum_eq_single j]
  · simp only [power,ite_true,Nat.choose_self,Nat.cast_one,one_mul,
      Nat.sub_self,iteratedDeriv_zero]
  · intro k _ hk
    rw [power,ite_eq_right hk,mul_zero,zero_mul]
  simp

lemma increment (j : ℕ) (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    {u : Line} (he : ∀ h, u h = f h + h^j*g h) :
    iteratedDeriv j u 0 = iteratedDeriv j f 0 + j.factorial*g 0 := by
  have hu : u = f + (fun h : ℝ => h^j * g h) := funext he
  rw [hu,iteratedDeriv_add (hf.of_le (by simp))
    (((show ContDiffAt ℝ j (fun h : ℝ => h) 0 from contDiffAt_id).pow j).mul (hg.of_le (by simp))),extract _ hg]

lemma exactly (j : ℕ) (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    {u : Line} (he : ∀ h, u h = f h + h^j*g h)
    (hg₀ : g 0 = -(j.factorial:ℝ)⁻¹ * iteratedDeriv j f 0) :
    iteratedDeriv j u 0 = 0 := by
  rw [increment j hf hg he,hg₀,neg_mul,mul_neg,← mul_assoc,mul_inv_cancel₀
    (by positivity : (j.factorial:ℝ) ≠ 0)]
  ring

end Corner.ShapeTaylor
