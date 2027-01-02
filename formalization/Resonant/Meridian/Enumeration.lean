module
public import Resonant.Meridian.Eigen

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


lemma normalized_vectors (L : Ladder) :
    Orthonormal ℂ (fun q => (Real.sqrt period:ℂ)⁻¹ • vector L q) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_smul_left,inner_smul_right,vector_inner,map_inv₀,Complex.conj_ofReal]
  split_ifs
  · have hp : (Real.sqrt period:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr positive).ne'
    have hh : (Real.sqrt period:ℂ)^2 = period := by rw [← Complex.ofReal_pow,Real.sq_sqrt positive.le]
    field_simp
    exact hh.symm
  · simp

lemma infinite_index {ι : Type*} (L : Ladder) (e : HilbertBasis ι ℂ H) : Infinite ι := by
  refine ⟨fun h => ?_⟩
  let := Fintype.ofFinite ι
  let := Module.Finite.of_basis e.toOrthonormalBasis.toBasis
  have := (normalized_vectors L).linearIndependent.finite
  exact _root_.not_finite Index

structure Resolution (P : Problem S) where
  val : ℕ → ℝ
  vec : ℕ → graph S.A
  basis : HilbertBasis ℕ ℂ H
  mono : Monotone val
  high : Tendsto val atTop atTop
  image : ∀ i, J S.A (vec i) = basis i
  eig : ∀ i, P.Eigen (val i) (vec i)

lemma resolve (P : Problem S) : Nonempty (Resolution P) := by
  obtain ⟨s,e,μ,hn,hm⟩ := P.decomposition
  choose u hu hr hp he using fun i => P.transport (e.orthonormal.1 i) (hn i) (hm i)
  let κ (i : s) := ((μ i)⁻¹).re
  have hf (a : ℝ) : {i | κ i ≤ a}.Finite := by
    have ht := IsCompactOperator.finite_setOf_le_norm_of_orthonormal
      (T := P.resolvent.toLinearMap) P.small e.orthonormal hm (show 0 < (|a|+1)⁻¹ by positivity)
    refine ht.subset fun i hi => ?_
    change (|a|+1)⁻¹ ≤ ‖μ i‖
    rw [← inv_inv ‖μ i‖,← norm_inv,hr i,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp i)]
    rw [← one_div,← one_div ((μ i)⁻¹).re]
    exact one_div_le_one_div_of_le (hp i)
      ((show κ i ≤ a from hi).trans ((le_abs_self a).trans (le_add_of_nonneg_right zero_le_one)))
  have := infinite_index S.L e
  obtain ⟨p,hp'⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le κ hf
  have ht := TauCeti.tendsto_comp_atTop_of_finite_setOf_le hf p.injective
  refine ⟨fun i => κ (p i) - P.shift,u ∘ p,e.reindex p.symm,
    fun _ _ hij => sub_le_sub (hp' hij) le_rfl,?_,?_,fun i => he (p i)⟩
  · rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [ht.eventually (eventually_ge_atTop (B+P.shift))] with n hn'
    exact le_sub_iff_add_le.mpr hn'
  · intro i
    rw [HilbertBasis.reindex_apply,Equiv.symm_symm]
    exact hu _


end Corner.Meridian
