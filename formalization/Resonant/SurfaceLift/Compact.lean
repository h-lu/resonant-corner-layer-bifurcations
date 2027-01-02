module
public import Resonant.SurfaceLift.Limit

@[expose] public noncomputable section
namespace Corner.SurfaceLift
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
  {r s t a b c h C K ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy Rep)
open Compression (lift lift_at lift_out inside lift_near)
variable {B : Sheet N} {A L M : ℝ} {ξ ζ : B.space} {v₁ v₂ : Space B.hd}

lemma transfer {ι X Y : Type} [MetricSpace X] [MetricSpace Y]
    (F : ι → X) (G : ι → Y) (ha : 0 < a)
    (he : ∀ i j, a * dist (F i) (F j)^2 ≤ dist (G i) (G j)^2)
    (ht : TotallyBounded (Set.range G)) : TotallyBounded (Set.range F) := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨t,hsub,ht,hcov⟩ := totallyBounded_iff_subset.mp ht _
    (Metric.dist_mem_uniformity (ε := √(a * ε^2)) (by positivity))
  choose φ hφ using fun y : t => show ∃ i, G i = y.val from hsub y.property
  let : Finite t := ht
  refine ⟨Set.range (F ∘ φ),finite_range _,?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hcov (mem_range_self i))
  obtain ⟨hyt,h⟩ := mem_iUnion.mp hy
  let z : t := ⟨y,hyt⟩
  refine mem_iUnion₂.mpr ⟨_,mem_range_self (f := F ∘ φ) z,?_⟩
  change dist (G i) z.val < _ at h
  rw [← hφ] at h
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  exact lt_of_mul_lt_mul_left ((he i (φ z)).trans_lt ((Real.lt_sqrt dist_nonneg).mp h)) ha.le

lemma compact (B : Sheet N) : IsCompactOperator B.J := by
  obtain ⟨T⟩ := Outside.collar B.hd
  obtain ⟨χ,hχ⟩ := RefBuild.cut_exists B.hd.tube.1
  obtain ⟨M,hb⟩ := bounds B.hd T hχ
  obtain ⟨a,ha,hl⟩ := RefBuild.compact_lower B.hd.surface_compact (size_cont B.hd hχ)
    (fun _ hy => size_pos B.hd hχ hy)
  choose v hv using build hχ T
  let c := fun ξ => Classical.choice (hv ξ)
  let S := closedBall (0 : B.space) 1
  apply (isCompactOperator_iff_totallyBounded_image_closedBall B.J.toLinearMap one_pos).mpr
  rw [image_eq_range]
  refine transfer _ (fun ξ : S => J B.hd (v ξ)) ha
    (fun ξ ζ => Chain.lower hχ hl (c ξ) (c ζ)) ?_
  refine (IsCompactOperator.totallyBounded_image_closedBall
    (f := (J B.hd).toLinearMap) (compact_J B.hd) (√(price B.d M))).subset ?_
  rintro _ ⟨ξ,rfl⟩
  refine ⟨v ξ,?_,rfl⟩
  rw [mem_closedBall,dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  have hx : ‖ξ.val‖ ≤ 1 := by simpa only [S,mem_closedBall,dist_zero_right] using ξ.property
  exact (Chain.upper hχ hb (c ξ)).trans
    (mul_le_of_le_one_right (price_pos B.hd hb.pos).le (pow_le_one₀ (norm_nonneg _) hx))

end Corner.SurfaceLift
