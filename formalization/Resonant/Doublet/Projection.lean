module
public import Resonant.Doublet.Coordinates

@[expose] public noncomputable section
namespace Corner.Doublet
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}
open Passage
variable {α β α' β' : ℂ} {I : Finset ℕ} {c₀ : ℕ → ℂ}

open Duo
variable {b₁ b₂ : ℝ} {u₁ u₂ : graph S.A} {X : ℂ × ℂ}


def Inside (R : Resolution P) (i j : ℕ) (y : graph S.A) :=
  ∀ k, k ≠ i → k ≠ j → Duo.coeff R y k = 0

lemma Cluster.inside (H : Cluster R M h a r K i j)
    (hy : P.Eigen b y) (hb : |b-a| < r) : Inside R i j y := by
  intro k h₁ h₂
  have hn : R.val k ≠ b := by
    intro he
    exact (H.outer k (by rwa [he])).elim h₁ h₂
  have he := eigen_left (R.eig k) y
  rw [(P.eigen_iff _ _).mp hy,R.image] at he
  exact (mul_eq_zero.mp (show ((R.val k:ℂ)-b)*Duo.coeff R y k = 0 by
    rw [Duo.coeff,sub_mul,he,sub_self])).resolve_left
      (sub_ne_zero.mpr (by exact_mod_cast hn))

lemma Match.zero (H : Match R i j u y) (hk : k = i ∨ k = j) : Duo.coeff R (u-y) k = 0 := by
  rw [Duo.coeff,map_sub,inner_sub_right,sub_eq_zero]
  rcases hk with rfl|rfl
  · exact H.1
  exact H.2

lemma Match.outside (H : Match R i j u y) (hc : Cluster R M h a r K i j)
    (hy : Inside R i j y) : Outside R a r u (u-y) := by
  refine ⟨fun k hk => H.zero (hc.outer k hk),fun k => ?_⟩
  by_cases hk : k = i ∨ k = j
  · exact Or.inr (H.zero hk)
  obtain ⟨h₁,h₂⟩ := not_or.mp hk
  left
  rw [Duo.coeff,map_sub,inner_sub_right,show ⟪R.basis k,J S.A y⟫_ℂ = 0 from hy k h₁ h₂,sub_zero]
  rfl

lemma Match.orth (H : Match R i j u y) (hy : Inside R i j y) :
    ⟪J S.A (u-y),J S.A y⟫_ℂ = 0 := by
  rw [← R.basis.tsum_inner_mul_inner]
  refine Eq.trans (b := ∑' _ : ℕ, (0:ℂ)) (tsum_congr ?_) (by simp)
  intro k
  by_cases hk : k = i ∨ k = j
  · rw [← inner_conj_symm (𝕜 := ℂ) (J S.A (u-y)) (R.basis k),
      show ⟪R.basis k,J S.A (u-y)⟫_ℂ = 0 from H.zero hk,map_zero,zero_mul]
  obtain ⟨h₁,h₂⟩ := not_or.mp hk
  rw [show ⟪R.basis k,J S.A y⟫_ℂ = 0 from hy k h₁ h₂,mul_zero]

lemma Match.pythagoras (H : Match R i j u y) (hy : Inside R i j y) :
    Rayleigh.mass u = Rayleigh.mass (u-y) + Rayleigh.mass y := by
  have he := H.orth hy
  have hf : ⟪J S.A y,J S.A (u-y)⟫_ℂ = 0 := by rw [← inner_conj_symm,he,map_zero]
  nth_rw 1 [← sub_add_cancel u y]
  rw [← Rayleigh.mass_eq,map_add,inner_add_left,inner_add_right,inner_add_right,
    he,hf,zero_add,add_zero,Complex.add_re,Rayleigh.mass_eq,Rayleigh.mass_eq]

lemma Match.energy (H : Match R i j u y) (hy : Inside R i j y) (he : P.Eigen b y)
    (hu : Residual M h P.T a ε u) :
    Rayleigh.energy P.T (u-y) - a * Rayleigh.mass (u-y) ≤
      ε * Real.sqrt (Rungs.weight M h (u-y)) := by
  have hz : ⟪u-y,defect P.T a y⟫_ℂ = 0 := by
    rw [defect,plus_pair,(P.eigen_iff _ _).mp he,H.orth hy,mul_zero,mul_zero,add_zero]
  have hm := energy_add P.T (-a) (u-y)
  rw [neg_mul,← sub_eq_add_neg] at hm
  rw [← hm,Rayleigh.energy,map_sub (plus S P.T (-a)),inner_sub_right,
    show ⟪u-y,plus S P.T (-a) y⟫_ℂ = 0 from hz,sub_zero]
  exact (Complex.re_le_norm _).trans (hu _)


end Corner.Doublet
