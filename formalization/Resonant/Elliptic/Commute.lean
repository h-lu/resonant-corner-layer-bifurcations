module
public import Resonant.Elliptic.Twice

/-! The test-function identity for a weak derivative of the solution,
with the derivative falling on a Lipschitz coefficient. -/
public noncomputable section
namespace Corner.Elliptic
open MeasureTheory Filter Set Topology Metric TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
variable {N n : ℕ}
open Physical
variable {O : Opens (E N)} {u : W O} {A : Coeff N} {V : Field N} {x : E N} {r : ℝ}
variable {e : E N} {D : E N → Form N} {w : W O}

lemma parts (h : Bounds O A V) (hs : SymmetricOn O A) (hu : Twice u) (hw : Partial u w e)
    (φ : 𝓓(O,ℝ)) (v : E N) :
    let f x := lineDeriv ℝ (component A φ v) x e * ⟪W1p.gradient u x,v⟫ +
        component A φ v x * ⟪W1p.gradient w x,v⟫
    Integrable f (volume.restrict (O : Set (E N))) ∧ (∫ y in (O : Set (E N)), f y) = 0 := by
  obtain ⟨z,hz⟩ := hu v
  obtain ⟨K,hK⟩ := component_lip h hs φ v
  have hc : HasCompactSupport (component A φ v) :=
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (component_support _ _ _)
  have h₁ := W1p.integrable_lineDeriv_mul_value z hK hc e
  have h₂ := W1p.integrable_mul_inner_gradient z hK.continuous hc e
  have hi := W1p.setIntegral_lineDeriv_mul_value_eq_neg (by norm_num) z hK hc
    ((component_support _ _ _).trans φ.tsupport_subset) e
  have he : (fun y => lineDeriv ℝ (component A φ v) y e * W1p.value z y +
      component A φ v y * ⟪W1p.gradient z y,e⟫) =ᵐ[volume.restrict (O : Set (E N))]
      (fun y => lineDeriv ℝ (component A φ v) y e * ⟪W1p.gradient u y,v⟫ +
        component A φ v y * ⟪W1p.gradient w y,v⟫) := by
    filter_upwards [partial_value hz,commute hw hz] with y hy hy'
    rw [hy,hy']
  exact ⟨(h₁.add h₂).congr he,(integral_congr_ae he.symm).trans
    ((integral_add h₁ h₂).trans (add_eq_zero_iff_eq_neg.mpr hi))⟩

lemma form_sum (T : Form N) (v z : E N) :
    ∑ i, T v (standard i) * ⟪z,standard i⟫ = T v z := by
  have he := congrArg (T v) (vector_sum z)
  simpa only [map_sum,map_smul,smul_eq_mul,inner_standard,mul_comm] using he

lemma parts_sum (h : Bounds O A V) (hs : SymmetricOn O A) (hu : Twice u)
    (hw : Partial u w e) (hd : RegularDirection O A e D) (φ : 𝓓(O,ℝ)) :
    let F x := D x (gradTest φ x) (W1p.gradient u x) +
      op A x (gradTest (dirTest φ e) x) (W1p.gradient u x) +
      op A x (gradTest φ x) (W1p.gradient w x)
    Integrable F (volume.restrict (O : Set (E N))) ∧ (∫ x in (O : Set (E N)), F x) = 0 := by
  let f i x := lineDeriv ℝ (component A φ (standard i)) x e * ⟪W1p.gradient u x,standard i⟫ +
    component A φ (standard i) x * ⟪W1p.gradient w x,standard i⟫
  have he : (fun x => ∑ i, f i x) =ᵐ[volume.restrict (O : Set (E N))] fun x =>
      D x (gradTest φ x) (W1p.gradient u x) +
        op A x (gradTest (dirTest φ e) x) (W1p.gradient u x) +
        op A x (gradTest φ x) (W1p.gradient w x) := by
    filter_upwards [ae_restrict_mem O.isOpen.measurableSet] with x hx
    have hh := fun i => component_line hd φ (standard i) hx
    simp only [f,hh,add_mul,Finset.sum_add_distrib,form_sum]
    exact congrArg (_ + ·) (form_sum _ _ _)
  have hi : ∀ i ∈ Finset.univ, Integrable (f i) (volume.restrict (O : Set (E N))) :=
    fun i _ => (parts h hs hu hw φ (standard i)).1
  refine ⟨(integrable_finsetSum _ hi).congr he,?_⟩
  exact (integral_congr_ae he.symm).trans ((integral_finsetSum _ hi).trans
    (Finset.sum_eq_zero fun i _ => (parts h hs hu hw φ (standard i)).2))

lemma energy_test (h : Bounds O A V) (u : W O) (φ : 𝓓(O,ℝ)) :
    let F x := op A x (gradTest φ x) (W1p.gradient u x)
    Integrable F (volume.restrict (O : Set (E N))) ∧
      energyFormH1 A 0 0 u (W1p.ofTestFunctionₗ volume O 2 φ) = ∫ x in (O : Set (E N)), F x := by
  let v := W1p.ofTestFunctionₗ volume O 2 φ
  have he : (fun x => matrixBilinearForm (A x) (W1p.gradient v x) (W1p.gradient u x))
      =ᵐ[volume.restrict (O : Set (E N))] fun x => op A x (gradTest φ x) (W1p.gradient u x) := by
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
    rw [show v = W1p.ofTestFunctionₗ volume O 2 φ from rfl,W1p.gradient_ofTestFunctionₗ,hx]
    rfl
  exact ⟨(h.int_grad u v).congr he,(energyFormH1_zero_zero_eq_setIntegral _ _ _).trans
    (integral_congr_ae he)⟩

end Corner.Elliptic
