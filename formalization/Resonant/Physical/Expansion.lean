module
public import Resonant.Physical.Form
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Reindex
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
public import TauCeti.Order.Northcott.Enumeration

/-! The shifted weak spectrum, enumerated with every multiplicity retained.
All eigenvectors are normalized in the original weighted measure. -/
@[expose] public noncomputable section
namespace Corner.Physical
open MeasureTheory Filter Set Topology Metric
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {b : Field N} {U : Family N} {h l a : ℝ} {c : Line}

structure Expansion (s : Setup d U h b c) where
  val : ℕ → ℝ
  vec : ℕ → Space s.geom
  basis : HilbertBasis ℕ ℝ (H d)
  mono : Monotone val
  limit : Tendsto val atTop atTop
  image : ∀ i, s.K (vec i) = basis i
  eig : ∀ i, s.Eigen (val i) (vec i)

lemma expansion (s : Setup d U h b c) : Nonempty (Expansion s) := by
  obtain ⟨a,ha⟩ := s.shift_exists
  have hB := s.coercive ha
  obtain ⟨S,e,κ,u,he,hp,_,hj,heq,_⟩ :=
    hB.exists_hilbertBasis_forall_apply_eq_smul_inner s.K_compact s.K_dense (s.B_symm a)
  have hJu : ∀ i, s.K (u i) = e i := by rw [he]; exact hj
  have hf := hB.finite_setOf_le_of_orthonormal s.K_compact e.orthonormal hp hJu heq
  have := infinite_index s.geom e
  obtain ⟨p,hp'⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le κ hf
  have ht := TauCeti.tendsto_comp_atTop_of_finite_setOf_le hf p.injective
  refine ⟨fun i => κ (p i) - a,u ∘ p,e.reindex p.symm,
    fun _ _ hij => sub_le_sub (hp' hij) le_rfl,?_,?_,?_⟩
  · rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [ht.eventually (eventually_ge_atTop (B+a))] with n hn
    exact le_sub_iff_add_le.mpr hn
  · intro i
    rw [HilbertBasis.reindex_apply,Equiv.symm_symm]
    exact hJu _
  · intro i
    rw [s.eigen_iff a,sub_add_cancel]
    exact heq _

namespace Setup
variable {s : Setup d U h b c} {v w : Space s.geom} {m : ℝ}

lemma Eigen.orthogonal (hv : s.Eigen l v) (hw : s.Eigen m w) (hne : l ≠ m) :
    ⟪s.K v,s.K w⟫ = 0 := by
  have hh := hw v
  rw [s.Q_symm w,real_inner_comm (s.K v),hv w] at hh
  exact (mul_eq_zero.mp ((sub_mul l m _).trans (sub_eq_zero.mpr hh))).resolve_left
    (sub_ne_zero.mpr hne)

end Setup

namespace Expansion
variable {s : Setup d U h b c} (A : Expansion s)

lemma ortho : Orthonormal ℝ fun i => s.K (A.vec i) := by
  simp only [A.image]
  exact A.basis.orthonormal

lemma weak (i) : WeakMode d U b c h (A.val i) (jet (A.vec i)) := by
  refine (s.weak_iff (rep _)).mpr ⟨?_,A.eig i⟩
  rw [real_inner_self_eq_norm_sq,A.ortho.1 i,one_pow]

lemma finite {S : Set ℝ} (hS : BddAbove S) : (A.val ⁻¹' S).Finite := by
  obtain ⟨B,hB⟩ := hS
  obtain ⟨n,hn⟩ := eventually_atTop.mp (A.limit.eventually (eventually_gt_atTop B))
  exact (finite_Iio n).subset fun i hi => lt_of_not_ge fun h =>
    (hn i h).not_ge (hB (show A.val i ∈ S from hi))

end Expansion
end Corner.Physical
