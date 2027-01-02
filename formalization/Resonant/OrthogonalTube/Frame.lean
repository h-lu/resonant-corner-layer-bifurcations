module
public import Resonant.CylinderOp.Conjugation

@[expose] public noncomputable section
namespace Corner.OrthogonalTube
open Set Filter Topology MeasureTheory JetPull
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N n m : ℕ} {x y z v w u : E N} {f : Field N} {M : Cylinder}
  {a b c h r t φ s g J : ℝ} {τ : Bool} {p q d e : Slot} {X : Slot → E N} 
  {A B C : Slot → ℝ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {F : Slot → Y}


/-- The last column vanishes in the planar case. -/
structure Ortho (τ : Bool) (g b : ℝ) (v w u : E N) : Prop where
  dim : N = if τ then 3 else 2
  gp : 0 < g
  bp : 0 < b
  vv : ⟪v,v⟫ = 1
  ww : ⟪w,w⟫ = g^2
  uu : ⟪u,u⟫ = if τ then b^2 else 0
  vw : ⟪v,w⟫ = 0
  vu : ⟪v,u⟫ = 0
  wu : ⟪w,u⟫ = 0

lemma Ortho.zero (h : Ortho false g b v w u) : u = 0 :=
  inner_self_eq_zero.mp (show ⟪u,u⟫ = 0 by simpa using h.uu)

lemma Ortho.plane (h : Ortho false g b v w u) :
    ∃ e : OrthonormalBasis (Fin 2) ℝ (E N), ⇑e = ![v,g⁻¹ • w] := by
  have hw : ⟪w,v⟫ = 0 := (real_inner_comm ..).trans h.vw
  have ho : Orthonormal ℝ ![v,g⁻¹ • w] := by
    apply orthonormal_iff_ite.mpr
    intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp <;> simp only [
        real_inner_smul_left,real_inner_smul_right,h.vv,h.ww,h.vw,hw] <;> norm_num
    field_simp [h.gp.ne']
  have hn := ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [E,h.dim])
  exact ⟨_,OrthonormalBasis.coe_mk ho hn.ge⟩

lemma Ortho.space (h : Ortho true g b v w u) :
    ∃ e : OrthonormalBasis (Fin 3) ℝ (E N), ⇑e = ![v,g⁻¹ • w,b⁻¹ • u] := by
  have hw : ⟪w,v⟫ = 0 := (real_inner_comm ..).trans h.vw
  have hu : ⟪u,v⟫ = 0 := (real_inner_comm ..).trans h.vu
  have ht : ⟪u,w⟫ = 0 := (real_inner_comm ..).trans h.wu
  have ho : Orthonormal ℝ ![v,g⁻¹ • w,b⁻¹ • u] := by
    apply orthonormal_iff_ite.mpr
    intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp <;> simp only [
        real_inner_smul_left,real_inner_smul_right,h.vv,h.ww,h.uu,h.vw,h.vu,h.wu,hw,hu,ht] <;> norm_num
    all_goals field_simp [h.gp.ne',h.bp.ne']
  have hn := ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [E,h.dim])
  exact ⟨_,OrthonormalBasis.coe_mk ho hn.ge⟩

lemma Ortho.resolve (h : Ortho τ g b v w u) (x : E N) :
    ⟪v,x⟫ • v + (⟪w,x⟫ / g^2) • w + (⟪u,x⟫ / b^2) • u = x := by
  have he (a c : ℝ) : a⁻¹ * c * a⁻¹ = c / a^2 := by rw [div_eq_mul_inv, ← inv_pow]; ring
  cases τ
  · obtain ⟨e,hf⟩ := h.plane
    simpa [Fin.sum_univ_two,hf,h.zero,real_inner_smul_left,smul_smul,he] using e.sum_repr' x
  · obtain ⟨e,hf⟩ := h.space
    simpa [Fin.sum_univ_three,hf,real_inner_smul_left,smul_smul,he] using e.sum_repr' x

lemma Ortho.detect (h : Ortho τ g b v w u)
    (hv : ⟪x,v⟫ = 0) (hw : ⟪x,w⟫ = 0) (hu : ⟪x,u⟫ = 0) : x = 0 := by
  rw [real_inner_comm] at hv hw hu
  simpa [hv,hw,hu] using
    (h.resolve x).symm

lemma Ortho.trace (h : Ortho τ g b v w u) (f : Field N) (x : E N) :
    Lap f x = Flatten.Hess f x v v + Flatten.Hess f x w w / g^2 +
      Flatten.Hess f x u u / b^2 := by
  cases τ
  · obtain ⟨e,hf⟩ := h.plane
    rw [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
    simp [Fin.sum_univ_two,hf,iteratedFDeriv_two_apply,h.zero,Flatten.Hess,div_eq_mul_inv]
    ring
  · obtain ⟨e,hf⟩ := h.space
    rw [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
    simp [Fin.sum_univ_three,hf,iteratedFDeriv_two_apply,Flatten.Hess,div_eq_mul_inv]
    ring


end Corner.OrthogonalTube
