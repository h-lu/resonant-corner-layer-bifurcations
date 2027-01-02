module
public import Resonant.Outside.Compact

/-! The image of a closed bounded convex subset of a Hilbert space
under a compact map is itself compact. Apply this to a coercive ellipsoid. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma onto_double (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] :
    Function.Surjective (NormedSpace.inclusionInDoubleDualWeak ℝ X) := by
  let R : X ≃ₗᵢ[ℝ] StrongDual ℝ X := InnerProductSpace.toDual ℝ X
  intro y
  obtain ⟨x,hx⟩ := R.surjective ((WeakDual.toStrongDual y).comp
    R.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨toWeakSpace ℝ X x,?_⟩
  apply WeakDual.toStrongDual.injective
  ext1 f
  obtain ⟨z,rfl⟩ := R.surjective f
  change R z x = WeakDual.toStrongDual y (R z)
  rw [show R z x = R x z from real_inner_comm x z,hx]
  rfl

lemma compact_image {T : X →L[ℝ] Y} (ht : IsCompactOperator T) {s : Set X}
    (hb : Bornology.IsBounded s) (hc : IsClosed s) (hv : Convex ℝ s) :
    IsCompact (T '' s) := by
  have hi := NormedSpace.isCompact_closure_of_isBounded ℝ X (toWeakSpace ℝ X '' s)
    (by rwa [preimage_image_eq _ (toWeakSpace ℝ X).injective])
    (by rw [(onto_double X).range_eq]; exact subset_univ _)
  rw [← hv.toWeakSpace_closure ℝ,hc.closure_eq] at hi
  have he : IsCompact (toWeakSpace ℝ Y '' (T '' s)) := by
    rw [image_image]
    have h := hi.image (WeakSpace.map T).continuous
    rwa [image_image] at h
  have hh := he.isClosed.preimage (toWeakSpaceCLM ℝ Y).continuous
  change IsClosed (toWeakSpace ℝ Y ⁻¹' (toWeakSpace ℝ Y '' (T '' s))) at hh
  rw [preimage_image_eq _ (toWeakSpace ℝ Y).injective] at hh
  rw [← hh.closure_eq]
  exact ht.isCompact_closure_image_of_bounded hb

structure Energy (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] where
  Q : X →L[ℝ] X →L[ℝ] ℝ
  sym : ∀ x y, Q x y = Q y x
  lower : ∃ c > (0:ℝ), ∀ x, c*‖x‖^2 ≤ Q x x

namespace Energy
variable (e : Energy X)
omit [CompleteSpace X] in
lemma pos {x : X} (hx : x ≠ 0) : 0 < e.Q x x := by
  obtain ⟨c,hc,h⟩ := e.lower
  exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hx))).trans_le (h x)

omit [CompleteSpace X] in
lemma nonneg (x : X) : 0 ≤ e.Q x x := by
  obtain ⟨c,hc,h⟩ := e.lower
  exact (mul_nonneg hc.le (sq_nonneg _)).trans (h x)

def unit := {x | e.Q x x ≤ 1}

omit [CompleteSpace X] in
lemma unit_convex : Convex ℝ e.unit := by
  intro x hx y hy a b ha hb hab
  have hxy := e.nonneg (x-y)
  change e.Q x x ≤ 1 at hx
  change e.Q y y ≤ 1 at hy
  change e.Q _ _ ≤ 1
  simp only [map_add,map_sub,map_smul,add_apply,sub_apply,smul_apply,smul_eq_mul] at hxy ⊢
  calc
    _ = (a+b)*(a*e.Q x x+b*e.Q y y) - a*b*(e.Q x x-e.Q x y-(e.Q y x-e.Q y y)) := by ring
    _ ≤ 1 := by
      rw [hab,one_mul]
      nlinarith [mul_nonneg (mul_nonneg ha hb) hxy]

lemma maximum {T : X →L[ℝ] Y} (ht : IsCompactOperator T) {g : Y → ℝ} (hg : Continuous g) :
    ∃ x ∈ e.unit, ∀ y ∈ e.unit, g (T y) ≤ g (T x) := by
  obtain ⟨c,hc,h⟩ := e.lower
  have hb : Bornology.IsBounded e.unit := by
    refine (isBounded_closedBall (x := (0:X)) (r := Real.sqrt (1/c))).subset ?_
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hc).mpr ((h x).trans hx))
  have hc' : IsClosed e.unit := isClosed_le (e.Q.continuous.clm_apply continuous_id) continuous_const
  have hn : (T '' e.unit).Nonempty := ⟨T 0,0,by simp [unit],rfl⟩
  obtain ⟨_,⟨x,hx,rfl⟩,hx'⟩ := (compact_image ht hb hc' e.unit_convex).exists_isMaxOn
    hn hg.continuousOn
  exact ⟨x,hx,fun y hy => hx' (mem_image_of_mem _ hy)⟩
end Energy
end Corner.Outside
