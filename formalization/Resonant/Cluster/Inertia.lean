module
public import Resonant.Cluster.Index
public import Resonant.Reduce.Regular
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Lw : Band A (Iio 0 \ I) m} {C : Resolution B h g}
    {Z : Frame B k} {M : MatrixR k}
namespace Tangent
variable (H : Tangent β h (u + h • w) T Z M) (G : Gap β h u T D 0 a)
    (hw : Narrow β a w)
include H G hw

lemma nullity (he : C.base = u + h • w) (P : Part C {0} n) :
    Module.finrank ℝ (LinearMap.ker M.toLinearMap) = n := by
  have hz (y : E n) : Acts h (u+h • w) (P.put y) 0 := by rw [← he]; exact P.null y
  let K := LinearMap.ker M.toLinearMap
  let r : E n →ₗ[ℝ] K :=
    ((get β k T).toLinearMap.comp P.put.toLinearMap).codRestrict K
      (fun y => H.kernel_proj (hz y))
  let s : K →ₗ[ℝ] E n := P.get.toLinearMap.comp (Z.toLinearMap.comp K.subtype)
  have hi : Function.Injective r := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hf : get β k T (P.put y) = 0 := congrArg Subtype.val hy
    have h₀ := G.injective_off hw (hz y) hf
    rw [← P.get_put y,h₀,map_zero]
  have hj : Function.Injective s := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hd := H.acts (y : E k)
    rw [← he,show M y = 0 from y.2,map_zero,mul_zero] at hd
    have h₀ := P.null_complete hd hy
    apply Subtype.ext
    change (y : E k) = 0
    rw [← H.left (y : E k),h₀,map_zero]
  rw [← Negative.dim n]
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective hj)
    (LinearMap.finrank_le_finrank_of_injective hi)

lemma linear_inj (hj : Function.Injective M) (v : X B)
    (hv : L (h^3) (u+h • w) v = 0) : v = 0 := by
  have hv' : Acts h (u+h • w) v 0 := by rw [Acts,hv,map_zero,smul_zero]
  exact G.injective_off hw hv' (hj ((H.kernel_proj hv').trans (map_zero _).symm))
end Tangent

lemma Selected.inertia (hs : Selected β U h u I T D a) (hc : 0 < c h)
    (hm : WCount B.d U β.field c h (Iio 0 \ I) m)
    (hw : Narrow β a w) (H : Tangent β h (u+h • w) T Z M)
    (hg : Solves B.d h g) (hr : Realizes B g (u+h • w)) :
    LiftInertia B.d h g M m := by
  obtain ⟨A,rfl,sp,ha⟩ := hs.spectrum
  have ext : Exterior A I a := ha
  obtain ⟨Lw⟩ := band_of_count A (bddAbove_Iio.mono sdiff_subset) hc hm
  obtain ⟨C⟩ := resolution B H.pos hg.2.1
  have he : C.base = A.base+h • w := ContinuousMap.ext hr
  obtain ⟨R⟩ := part C (Iio 0) bddAbove_Iio
  obtain ⟨P⟩ := part C {0} bddAbove_singleton
  have hn := le_antisymm (H.neg_le hs.margin hw sp ext he Lw R)
    (H.le_neg hs.margin hw sp ext he Lw R)
  exact ⟨_,_,⟨H.symmetric,Negative.dim _,rfl,H.nullity hs.gap hw he P⟩,
    ⟨hn ▸ R.count,P.count⟩,fun hj => local_branch hg hr (H.linear_inj hs.gap hw hj.1)⟩

lemma Selected.off (hs : Selected β U h u I T D a) (hc : 0 < c h) :
    ∃ m, WCount B.d U β.field c h (Iio 0 \ I) m := by
  obtain ⟨A,_⟩ := hs.spectrum
  exact ⟨_,A.count (bddAbove_Iio.mono sdiff_subset) hc⟩


end Corner.Cluster
