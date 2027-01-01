module
public import Resonant.RootAnnulus.Right
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

@[expose] public noncomputable section
namespace Corner.CircleFrame
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
variable {θ φ ρ₀ ν : E 1} {z w₀ : E 2} {R : ℝ}

def line : E 1 ≃ₗᵢ[ℝ] ℝ :=
  { (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 1)).toLinearMap with
    invFun := EuclideanSpace.single 0
    left_inv := by
      intro x
      ext i
      have hi := Subsingleton.elim i (0:Fin 1)
      subst i
      simp
    right_inv := by intro t; simp
    norm_map' := by
      intro x
      change ‖x 0‖ = ‖x‖
      have h := EuclideanSpace.norm_sq_eq x
      rw [Fin.sum_univ_one] at h
      nlinarith [norm_nonneg x,norm_nonneg (x 0)] }

lemma read (x : E 1) : line x = x 0 := rfl

lemma write (t : ℝ) : line.symm t = EuclideanSpace.single 0 t := rfl

lemma length (x : E 1) : ‖x‖ = |line x| := by rw [← Real.norm_eq_abs,line.norm_map]

lemma inner (x y : E 1) : ⟪x,y⟫ = line x * line y := by
  rw [← line.inner_map_map,Real.inner_apply,mul_comm]

def shift := line.symm period

lemma shift_eq (i : Fin 1) : EuclideanSpace.single i period = shift := by
  rw [Subsingleton.elim i 0]
  rfl

def Fundamental {k : ℕ} (x : E k) := ∀ i, x i ∈ Ico 0 period

lemma domain (x : E 1) : Fundamental x ↔ line x ∈ Ico 0 period :=
  ⟨fun h => h 0,fun h i => by rw [Subsingleton.elim i 0]; exact h⟩

end Corner.CircleFrame
