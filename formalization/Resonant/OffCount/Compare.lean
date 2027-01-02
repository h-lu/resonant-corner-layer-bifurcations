module
public import Resonant.OffCount.Estimate

@[expose] public noncomputable section
namespace Corner.OffCount
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var
  shrink_fst inv_power)
open LogBounds (ref)
variable {F₀ : ι → Frame B k} {M₀ : ι → MatrixR k} {l : ι → Cluster.Levels k}
  {d : ℝ}

open CenterMotion
variable {A' : Cluster.Spectrum β U t} {G : Band A I n} {G' : Band A' J m}

lemma compare (E : Transport β h A.base t A'.base q r) (hr : 0 < r)
    (hI : ∀ i, A.val i ∈ I → A.val i ≤ a) (hJ : ∀ i, A'.val i ∉ J → b ≤ A'.val i)
    (hgap : r * (a + ‖q‖) < b) (G : Band A I n) (G' : Band A' J m) :
    n ≤ m := by
  let L := (get β m G'.put).toLinearMap.comp G.put.toLinearMap
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    intro x hz
    by_contra hx
    have hp := β.mass_pos (u := G.put x) (by
      intro h
      exact hx (G.ortho.inj (h.trans (map_zero _).symm)))
    have he := lower hJ G' ((E _ _).mp (G.invariant x)) hz
    rw [map_smul,smul_apply,smul_eq_mul,map_add,
      add_apply] at he
    have hh := he.trans (mul_le_mul_of_nonneg_left (add_le_add (upper hI G x)
      (form q (G.put x))) hr.le)
    rw [← add_mul,← mul_assoc] at hh
    exact (mul_lt_mul_of_pos_right hgap hp).not_ge hh
  simpa only [finrank_euclideanSpace_fin] using LinearMap.finrank_le_finrank_of_injective hi

lemma equality (H : Wide β U c h a k) (hc : 0 < c h) (ha : 0 < a)
    (E : Transport β h A.base t A'.base q r) (hr : r ∈ Icc (3/4) (5/4))
    (hq : ‖q‖ ≤ a/8) (G : Band A (Iio (-a)) n) (G' : Band A' (Iio (-a)) m) :
    n = m := by
  have hp : 0 < r := by linarith [hr.1]
  have hw (i : ℕ) : |A.val i| ≤ a/4 ∨ 2*a ≤ |A.val i| := by
    obtain ⟨f,hf⟩ := A.normalized hc i
    exact H.2 _ _ hf
  apply le_antisymm
  · refine compare E hp (a := -(2*a)) (b := -a) ?_ ?_ ?_ G G'
    · intro i hi
      have hu := hw i
      rw [abs_le,le_abs] at hu
      rw [mem_Iio] at hi
      rcases hu with ⟨_,_⟩ | hr | hr <;> linarith
    · exact fun _ hi => le_of_not_gt hi
    · nlinarith [hr.1]
  · refine compare (reverse E hp) (inv_pos.mpr hp) (a := -a) (b := -(a/4)) ?_ ?_ ?_ G' G
    · exact fun _ hi => le_of_lt hi
    · intro i hi
      have hu := hw i
      rw [abs_le,le_abs] at hu
      rw [mem_Iio,not_lt] at hi
      rcases hu with ⟨_,_⟩ | hr | hr <;> linarith
    · rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hp,inv_mul_lt_iff₀ hp]
      nlinarith [hr.2]

end Corner.OffCount
