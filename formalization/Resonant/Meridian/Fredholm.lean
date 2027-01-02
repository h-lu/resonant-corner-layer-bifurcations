module
public import Resonant.Meridian.Enumeration

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}
variable {L : Ladder}
variable {S : Scale} {A : Weight}
variable {u₀ u₁ : graph A} {v₀ v₁ : graph S.A}
variable {P : Problem S}


namespace Problem

variable (P : Problem S)

def perturb : Op S := (P.shift:ℂ) • (P.solve.comp (J S.A))

lemma perturb_small : IsCompactOperator P.perturb :=
  ((compact S).clm_comp P.solve).smul (P.shift:ℂ)

lemma restore (u : graph S.A) : P.R ((1 - P.perturb : Op S) u) = P.T u := by
  change P.R (u - (P.shift:ℂ) • P.solve (J S.A u)) = _
  rw [map_sub,map_smul,P.eval]
  exact add_sub_cancel_right _ _

lemma closed_range : IsClosed (P.T.toLinearMap.range : Set (graph S.A)) := by
  let K : Op S := 1 - P.perturb
  have hk : IsClosed (K.toLinearMap.range : Set (graph S.A)) :=
    IsCompactOperator.isClosed_range_one_sub (K := P.perturb) P.perturb_small
  have he : (P.T.toLinearMap.range : Set (graph S.A)) =
      P.R.inverse ⁻¹' (K.toLinearMap.range : Set (graph S.A)) := by
    ext u
    change (∃ w, P.T w = u) ↔ ∃ w, K w = P.R.inverse u
    exact exists_congr fun w => by
      rw [← P.restore,eq_comm,← P.invertible.inverse_apply_eq]
      exact eq_comm
  rw [he]
  exact hk.preimage P.R.inverse.continuous

lemma range_eq : P.T.toLinearMap.range = P.T.toLinearMap.kerᗮ := by
  have hs : P.T.toLinearMap.IsSymmetric := P.symm
  rw [← hs.orthogonal_range,Submodule.orthogonal_orthogonal_eq_closure]
  apply SetLike.coe_injective
  rw [Submodule.topologicalClosure_coe,P.closed_range.closure_eq]

lemma null_iff (v : graph S.A) : P.Eigen 0 v ↔ P.T v = 0 := by
  simp [Eigen]

lemma solve_iff (y : H) : (∃ u, P.T u = dual S y) ↔
    ∀ v, P.Eigen 0 v → ⟪J S.A v,y⟫_ℂ = 0 := by
  change dual S y ∈ P.T.toLinearMap.range ↔ _
  rw [P.range_eq,Submodule.mem_orthogonal]
  simp only [LinearMap.mem_ker,dual_pair,P.null_iff]
  rfl

lemma injective_of_null (hh : ∀ v, P.Eigen 0 v → v = 0) : Function.Injective P.T :=
  (injective_iff_map_eq_zero _).mpr fun u hu => hh u ((P.null_iff u).mpr hu)

end Problem


end Corner.Meridian
