module
public import Resonant.ShapeGraph.Continuous

@[expose] public noncomputable section
namespace Corner.ShapeGraph
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : ℝ → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers
variable {K : Set ℝ} {H : Line} {U : ℝ → Levels} {Y : ℝ → Cylinder}
  {W : ℝ → Traveling} {P : Revolution} {σ τ : Bool} {l k d q : ℕ} {z u w : ℝ}
variable {J D : Set ℝ}


lemma lower_bound (hj : OrdConnected J) (hf : LocallyLipschitzOn J f)
    (hd : ∀ᵐ t ∂volume.restrict J, c ≤ deriv f t) (hx : x ∈ J) (hy : y ∈ J) (hxy : x ≤ y) :
    (y-x)*c ≤ f y-f x := by
  have hs : Icc x y ⊆ J := hj.out hx hy
  obtain ⟨D,hD⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    isCompact_Icc (hf.mono hs)
  exact ac_bound (LipschitzOnWith.absolutelyContinuousOnInterval (K := D)
    (by rwa [uIcc_of_le hxy])) hxy (ae_restrict_of_ae_restrict_of_subset hs hd)

lemma inverse_bound (hj : OrdConnected J) (hf : LocallyLipschitzOn J f)
    (hd : ∀ᵐ t ∂volume.restrict J, c ≤ deriv f t) (hx : x ∈ J) (hy : y ∈ J) :
    |y-x| * c ≤ |f y-f x| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (lower_bound hj hf hd hx hy h).trans (le_abs_self _)
  rw [abs_sub_comm,abs_sub_comm (f y),abs_of_nonneg (sub_nonneg.mpr h)]
  exact (lower_bound hj hf hd hy hx h).trans (le_abs_self _)

lemma direct_bound (hj : OrdConnected J) (hf : LocallyLipschitzOn J f)
    (hd : ∀ᵐ t ∂volume.restrict J, |deriv f t| ≤ c) (hx : x ∈ J) (hy : y ∈ J) :
    |f y-f x| ≤ c * |y-x| := by
  have hd' : ∀ᵐ t ∂volume.restrict J, -c ≤ deriv (-f) t := by
    filter_upwards [hd] with t ht
    rw [deriv.neg]
    exact neg_le_neg (abs_le.mp ht).2
  have h₁ := fun {x y} (hx : x ∈ J) (hy : y ∈ J) (h : x ≤ y) =>
    lower_bound hj hf (hd.mono fun _ ht => (abs_le.mp ht).1) hx hy h
  have h₂ := fun {x y} (hx : x ∈ J) (hy : y ∈ J) (h : x ≤ y) =>
    lower_bound hj hf.neg hd' hx hy h
  rcases le_total x y with h|h
  · have hh := h₂ hx hy h
    simp only [Pi.neg_apply] at hh
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_le]
    constructor <;> linarith only [h₁ hx hy h,hh]
  have hh := h₂ hy hx h
  simp only [Pi.neg_apply] at hh
  rw [abs_sub_comm y,abs_of_nonneg (sub_nonneg.mpr h),abs_le]
  constructor <;> linarith only [h₁ hy hx h,hh]


end Corner.ShapeGraph
