module
public import Resonant.SurfaceSpec.Dual

@[expose] public noncomputable section
namespace Corner.SurfaceSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}

structure Expansion (s : DataSet B a V ρ) where
  val : ℕ → ℝ
  vec : ℕ → B.space
  basis : HilbertBasis ℕ ℝ B.L2
  mono : Monotone val
  limit : Tendsto val atTop atTop
  image : ∀ i, s.K (vec i) = basis i
  eig : ∀ i, s.Eigen (val i) (vec i)

lemma expansion (s : DataSet B a V ρ) : Nonempty (Expansion s) := by
  obtain ⟨r,hB⟩ := s.coercive
  obtain ⟨S,e,κ,u,he,hp,_,hj,heq,_⟩ :=
    hB.exists_hilbertBasis_forall_apply_eq_smul_inner s.compact s.dense (s.symm_plus r)
  have hJu : ∀ i, s.K (u i) = e i := by rw [he]; exact hj
  have hf := hB.finite_setOf_le_of_orthonormal s.compact e.orthonormal hp hJu heq
  have := Surface.infinite_index B s.ne e
  obtain ⟨p,hp'⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le κ hf
  have ht := TauCeti.tendsto_comp_atTop_of_finite_setOf_le hf p.injective
  refine ⟨fun i => κ (p i) - r,u ∘ p,e.reindex p.symm,
    fun _ _ hij => sub_le_sub (hp' hij) le_rfl,?_,?_,?_⟩
  · rw [Filter.tendsto_atTop]
    intro L
    filter_upwards [ht.eventually (eventually_ge_atTop (L+r))] with n hn
    exact le_sub_iff_add_le.mpr hn
  · intro i
    rw [HilbertBasis.reindex_apply,Equiv.symm_symm]
    exact hJu _
  · intro i
    rw [s.eigen_iff r,sub_add_cancel]
    exact heq _

namespace DataSet
variable {s : DataSet B a V ρ} {v₁ v₂ : B.space} {l' : ℝ}

lemma Eigen.orthogonal (hv : s.Eigen l v₁) (hw : s.Eigen l' v₂) (hne : l ≠ l') :
    ⟪s.K v₁,s.K v₂⟫ = 0 := by
  have hh := hw v₁
  rw [s.symm v₂,real_inner_comm (s.K v₁),hv v₂] at hh
  exact (mul_eq_zero.mp ((sub_mul l l' _).trans (sub_eq_zero.mpr hh))).resolve_left
    (sub_ne_zero.mpr hne)

end DataSet

namespace Expansion
variable {s : DataSet B a V ρ} (A : Expansion s)

lemma ortho : Orthonormal ℝ fun i => s.K (A.vec i) := by
  simp only [A.image]
  exact A.basis.orthonormal

lemma finite {S : Set ℝ} (hS : BddAbove S) : (A.val ⁻¹' S).Finite := by
  obtain ⟨L,hB⟩ := hS
  obtain ⟨n,hn⟩ := eventually_atTop.mp (A.limit.eventually (eventually_gt_atTop L))
  exact (finite_Iio n).subset fun i hi => lt_of_not_ge fun h =>
    (hn i h).not_ge (hB (show A.val i ∈ S from hi))

end Expansion

end Corner.SurfaceSpec
