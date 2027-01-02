module
public import Proofs.Spectrum.Basis

/-! Variational characterization without any a priori nodal information. -/
public noncomputable section
namespace Tangential.LineForm
open Filter Set
open scoped RealInnerProductSpace
variable {A : Weight}

theorem rayleigh {ι : Type*} (b : HilbertBasis ι ℝ H) {κ : ι → ℝ}
    {u : ι → graph A} (hj : ∀ i, J A (u i) = b i) (he : ∀ i, Eigen (u i) (κ i))
    {a : ℝ} (ha : ∀ i, a ≤ κ i) (v : graph A) :
    a * ‖J A v‖^2 ≤ ‖v‖^2 := by
  classical
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  apply le_of_tendsto (((b.hasSum_inner_mul_inner (J A v) (J A v)).mul_left a))
  apply Eventually.of_forall
  intro s
  let c := fun i => ⟪b i,J A v⟫
  have sm (i : ι) (x : graph A) : ⟪c i • u i,x⟫ = c i * ⟪u i,x⟫ :=
    real_inner_smul_left (u i) x (c i)
  let w := ∑ i ∈ s, c i • u i
  have hw : ∀ i ∈ s, ⟪b i,J A w⟫ = c i := by
    intro i hi
    simp only [w,map_sum,map_smul,hj,inner_sum,real_inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal]
    simp [hi]
  have heq : ⟪w,v-w⟫ = 0 := by
    unfold w at *
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [sm i,he i,hj,map_sub,inner_sub_right,hw _ hi]
    simp [c]
  have hn : 0 ≤ ⟪v-w,v-w⟫ := by rw [real_inner_self_eq_norm_sq]; positivity
  have hle : ⟪w,v⟫ ≤ ⟪v,v⟫ := by
    rw [inner_sub_left,heq,inner_sub_right,real_inner_comm w v] at hn
    linarith
  refine le_trans ?_ hle
  unfold w
  rw [sum_inner]
  apply Finset.sum_le_sum
  intro i _
  rw [sm i,he i,hj,real_inner_comm (b i) (J A v)]
  unfold c
  nlinarith [mul_le_mul_of_nonneg_right (ha i) (sq_nonneg ⟪b i,J A v⟫)]

theorem attained {κ : ℝ} (hl : ∀ u : graph A, κ * ‖J A u‖^2 ≤ ‖u‖^2)
    {u : graph A} (he : ‖u‖^2 = κ * ‖J A u‖^2) : Eigen u κ := by
  intro v
  let F := fun t : ℝ => u + t • v
  let G := fun t : ℝ => ‖F t‖^2 - κ * ‖J A (F t)‖^2
  have hm : IsLocalMin G 0 := by
    have h0 : G 0 = 0 := by simp only [G,F,zero_smul,add_zero,he,sub_self]
    exact Eventually.of_forall fun t => h0.le.trans (sub_nonneg.mpr (hl (F t)))
  have hd : HasDerivAt F v 0 := by
    simpa [F] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u
  have hd' : HasDerivAt (fun t => J A (F t)) (J A v) 0 :=
    (J A).hasFDerivAt.comp_hasDerivAt 0 hd
  have h1 := hm.hasDerivAt_eq_zero (hd.norm_sq.sub (hd'.norm_sq.const_mul κ))
  simp only [F,zero_smul,add_zero] at h1
  linarith

end Tangential.LineForm

