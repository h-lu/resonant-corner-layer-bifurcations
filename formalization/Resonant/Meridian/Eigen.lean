module
public import Resonant.Meridian.Resolvent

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

def Eigen (P : Problem S) (a : ℝ) (u : graph S.A) :=
  P.T u = (a:ℂ) • dual S (J S.A u)

lemma eigen_iff (P : Problem S) (a : ℝ) (u : graph S.A) : P.Eigen a u ↔
    ∀ w, ⟪w,P.T u⟫_ℂ = (a:ℂ)*⟪J S.A w,J S.A u⟫_ℂ := by
  constructor
  · intro h w
    rw [show P.T u = _ from h,inner_scale_right,dual_pair]
  · intro h
    apply ext_inner_left ℂ
    intro w
    rw [h,inner_scale_right,dual_pair]

lemma eigen_shift (P : Problem S) (a : ℝ) (u : graph S.A) :
    P.Eigen (a-P.shift) u ↔ P.R u = (a:ℂ) • dual S (J S.A u) := by
  change P.T u = _ ↔ P.T u + (P.shift:ℂ) • dual S (J S.A u) = _
  rw [Complex.ofReal_sub,sub_smul,eq_sub_iff_add_eq]

lemma Eigen.scale (h : P.Eigen a v₀) (z : ℂ) : P.Eigen a (z • v₀) := by
  unfold Eigen at *
  rw [map_smul,h,map_smul,map_smul,smul_comm]

lemma Eigen.orthogonal (h : P.Eigen a v₀) (k : P.Eigen b v₁) (hne : a ≠ b) :
    ⟪J S.A v₀,J S.A v₁⟫_ℂ = 0 := by
  have he := P.symm v₀ v₁
  unfold Eigen at *
  rw [h,k,inner_scale_left,inner_scale_right,Complex.conj_ofReal,dual_pair',dual_pair] at he
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr he))).resolve_left
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))

lemma real_value (P : Problem S) (u : graph S.A) (hn : ‖J S.A u‖ = 1)
    (he : P.R u = s • dual S (J S.A u)) : s = (s.re:ℂ) ∧ 0 < s.re := by
  have h₁ : ⟪u,P.R u⟫_ℂ = s := by
    rw [he,inner_scale_right,dual_pair,inner_self_eq_norm_sq_to_K,hn]
    simp
  have h₂ : conj s = s := by
    rw [← h₁]
    exact (inner_conj_symm (P.R u) u).trans (P.symmetry u u)
  have hp : 0 < ‖u‖ := zero_lt_one.trans_le (hn ▸ (graph_bounds u).1)
  have hh := (mul_pos P.pos (sq_pos_of_pos hp)).trans_le (P.coercive u)
  rw [h₁] at hh
  refine ⟨Complex.ext rfl ?_,hh⟩
  have hi := congrArg Complex.im h₂
  rw [Complex.conj_im] at hi
  rw [Complex.ofReal_im]
  linarith

lemma transport (P : Problem S) (hn : ‖y‖ = 1) (hs : s ≠ 0) (he : P.resolvent y = s • y) :
    ∃ u, J S.A u = y ∧ s⁻¹ = ((s⁻¹).re:ℂ) ∧ 0 < (s⁻¹).re ∧ P.Eigen ((s⁻¹).re-P.shift) u := by
  let u := s⁻¹ • P.solve y
  have hj : J S.A u = y := by
    rw [show J S.A u = s⁻¹ • P.resolvent y from map_smul _ _ _,he,inv_smul_smul₀ hs]
  have hu : P.R u = s⁻¹ • dual S (J S.A u) := by
    rw [hj,show P.R u = s⁻¹ • P.R (P.solve y) from map_smul _ _ _,P.eval]
  obtain ⟨hr,hp⟩ := P.real_value u (hj ▸ hn) hu
  refine ⟨u,hj,hr,hp,?_⟩
  rw [P.eigen_shift]
  exact hu.trans (congrArg (· • dual S (J S.A u)) hr)

end Problem


end Corner.Meridian
