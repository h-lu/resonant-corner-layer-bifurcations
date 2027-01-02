module
public import Resonant.Compare.Empty
public import Resonant.Locality.Ordered

@[expose] public noncomputable section
namespace Corner.Compare
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
open NormalGap
variable {W : Coeff N} {P Q : Line} {K H : ℝ}
open RayForm
variable {z e ξ ζ : E N} {p m b₀ : Field N} {F G : E N → Line}
open Folds Reduce
variable {B₀ : Base N} {i j k m₀' : ℕ} {f₀ g₀ : Field N}

lemma difference (A : Resolution B₀ h f₀) (A' : Resolution B₀ h g₀)
    (hδ : 0 ≤ δ) (he : SupLE B₀.d (g₀ - f₀) (h*δ)) (i : ℕ) :
    |A'.val i - A.val i| ≤ 2*δ := by
  have hh := A.pos
  let z := h⁻¹ • (A'.base - A.base)
  have ht : A'.base = A.base + h • z := by simp [z,smul_inv_smul₀ hh.ne']
  refine (RankOne.lifted_distance ht i).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hb : ‖A'.base - A.base‖ ≤ h*δ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    exact (Real.norm_eq_abs _).le.trans (he _ x.2)
  rw [show z = _ • _ from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hh).le]
  exact (mul_le_mul_of_nonneg_left hb (inv_pos.mpr hh).le).trans_eq (inv_mul_cancel_left₀ hh.ne' _)

lemma perturb (hd : Geometry d) (hf : ClassicalField d f₀) (hu : Solves d h u)
    (hδ : δ ∈ Icc 0 (c/4)) (he : SupLE d (u - f₀) (h*δ))
    (hc : CompareAt v d D W h c ε f₀) :
    CompareAt v d D W h (c/2) (ε+2*δ) u := by
  let B₀ : Base N := ⟨d,hd⟩
  obtain ⟨A⟩ := resolution B₀ hu.1 hf
  obtain ⟨A'⟩ := resolution B₀ hu.1 hu.2.1
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨b,a,hb,ha,ht⟩ := hc _ hi
  have h := difference A A' hδ.1 he j
  rw [ordered_unique (Locality.order A j) hb] at h
  refine ⟨_,_,Locality.order A' j,ha,fun hmin => ?_⟩
  have hm : min b a ≤ c := by
    rcases min_le_iff.mp hmin with h'|h'
    · exact min_le_of_left_le (by linarith [(abs_le.mp h).1,hδ.2])
    · exact min_le_of_right_le (by linarith [hδ.1,hδ.2])
  exact (abs_sub_le _ b _).trans ((add_le_add h (ht hm)).trans_eq (add_comm ..))


end Corner.Compare
