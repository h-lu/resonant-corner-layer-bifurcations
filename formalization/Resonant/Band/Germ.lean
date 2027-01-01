module
public import Resonant.Band.Points

@[expose] public noncomputable section
namespace Corner.Band
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Strip Trial
variable {F G : Strip.Field} {I J₀ : Axis} {p₀ : Plane}
open Asymptotics FlatForm
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]


structure Smooth (F : Strip.Field) : Prop where
  per : Strip.Periodic F
  reg : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, ContDiffAt ℝ ∞ F (t,x)

lemma Smooth.at_zero (hF : Smooth F) (x : ℝ) : ContDiffAt ℝ ∞ F (0,x) :=
  hF.reg.self_of_nhds x

lemma Smooth.partial (hF : Smooth F) (p : Plane) :
    Smooth (fun r => fderiv ℝ F r p) := by
  refine ⟨hF.per.deriv p,?_⟩
  filter_upwards [hF.reg] with t ht x
  exact ((ht x).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma Smooth.bounded (hF : Smooth F) :
    (fun q => F (loc q)) =O[limit] fun _ => (1:ℝ) := by
  obtain ⟨a,b,_,hb,ha⟩ := exists_Icc_mem_subset_of_mem_nhds hF.reg
  have hc : ContinuousOn F (Icc a b ×ˢ Icc 0 period) := fun p hp =>
    (ha hp.1 p.2).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  apply IsBigO.of_bound C
  filter_upwards [near.eventually hb] with q hq
  obtain ⟨x,hx,he⟩ := (hF.per (loc q).1).exists_mem_Ico₀ Meridian.positive (loc q).2
  rw [norm_one,mul_one,show F (loc q) = F ((loc q).1,x) from he]
  exact hC _ ⟨hq,Ico_subset_Icc_self hx⟩

lemma Smooth.change (hF : Smooth F) :
    (fun q => F (loc q) - F (0,q.p.2)) =O[limit] E := by
  obtain ⟨a,b,h0,hb,ha⟩ := exists_Icc_mem_subset_of_mem_nhds hF.reg
  let K := Icc a b ×ˢ Icc 0 period
  have hc : ContinuousOn (fderiv ℝ F) K := fun p hp =>
    ((ha hp.1 p.2).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  apply IsBigO.of_bound |C|
  filter_upwards [near.eventually hb] with q hq
  let t := (loc q).1
  have hp := (hF.per t).sub (hF.per 0)
  obtain ⟨x,hx,he⟩ := hp.exists_mem_Ico₀ Meridian.positive q.p.2
  have hx' := Ico_subset_Icc_self hx
  change ‖F (t,q.p.2) - F (0,q.p.2)‖ ≤ _
  rw [show F (t,q.p.2) - F (0,q.p.2) = F (t,x) - F (0,x) from he]
  have ht := ((convex_Icc a b).prod (convex_Icc 0 period)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := F) (fun p (hp : p ∈ K) => (ha hp.1 p.2).differentiableAt (by simp))
    (fun p hp => (hC p hp).trans (le_abs_self C))
    (show ((0:ℝ),x) ∈ K from ⟨h0,hx'⟩) (show (t,x) ∈ K from ⟨hq,hx'⟩)
  refine ht.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  rw [Prod.mk_sub_mk,sub_zero,sub_self,Prod.norm_mk,_root_.norm_zero,max_eq_left (norm_nonneg _)]
  change ‖q.h * q.p.1‖ ≤ ‖q.h * W q‖
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left ((zW q).trans (le_abs_self _)) (norm_nonneg _)


end Corner.Band
