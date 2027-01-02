module
public import Resonant.Separation.Short

@[expose] public noncomputable section
namespace Corner.Separation
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ : ℝ}
open Directional Corner.Germ
variable {P W : ℝ}

structure Source (B : Base N) (R : Regime ι) (L A₀ T p : ℝ) (f : ι → RealPath N) : Prop
    extends Paths B R L A₀ T p f where
  tiny : ∀ K : ℝ, 0 < K → ∃ C > 0, ∀ᶠ i in R.l, RealSmall B.d.Ω (R.h i) p (f i) (C * R.h i^K)

namespace Source
variable (s : Source B R L A₀ T p f)
include s

lemma small (K : ℝ) : ∀ᶠ i in R.l, RealSmall B.d.Ω (R.h i) p (f i) (R.h i^K) := by
  obtain ⟨C,_,hc⟩ := s.tiny (|K|+1) (by positivity)
  filter_upwards [hc,R.down.eventually (Zoom.absorb C K)] with i hi h
  refine ⟨hi.1.trans h,fun t ht y hy => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hi.2 t ht y hy
  exact ⟨h₁.trans h,h₂.trans h,h₃.trans h⟩

lemma slope : Cost (narrow R) true (fun z => ((f z.1).graph 0).b z.2) := by
  have h : Cost R true (fun i => ((f i).graph 0).b 0) :=
    fun K => (s.small K).mono fun _ hi => hi.1
  exact ((changed (s.eigen 1)).add (narrowed h)).congr (Eventually.of_forall fun _ =>
    (sub_add_cancel ..).symm)

lemma residual_flat : Cost (during R p) true
    (fun z => errD B ((f z.1).data 0) ((f z.1).ref 0) (R.h z.1) z.2) := by
  intro K
  apply over_iff.mpr
  filter_upwards [s.small K,s.slices,R.pos] with i hi hs hp t ht
  apply (ContinuousMap.norm_le _ (Real.rpow_nonneg hp.le K)).mpr
  intro y
  rw [← (hs.self_of_nhds t ht).err_real y]
  exact (hi.2 t ht _ y.2).1

lemma controls : ScalarModel.Bounds (A := X B) (narrow R)
    (fun z => massD B ((f z.1).graph 0) z.2) (fun z => ((f z.1).graph 0).b z.2)
    (fun z => opD B ((f z.1).data 0) ((f z.1).ref 0) ((f z.1).graph 0) (R.h z.1) z.2)
    (fun z => vecD B ((f z.1).graph 0) z.2)
    (fun z => errD B ((f z.1).data 0) ((f z.1).ref 0) (R.h z.1) z.2)
    (fun z => pair B (vecD B ((f z.1).graph 0) z.2)) := by
  have hv := narrow_cost (s.vector 0).base.val
  exact ⟨(shrink R p).eventually s.mass_pos,narrow_cost (s.moment 0).base.val,
    narrow_cost (s.inv_mass 0).base.val,s.slope,narrow_cost (s.right 0).base.val,hv,
    narrow_cost s.residual_flat,dual_cost (Y := X B) (pair B) hv⟩

end Source
end Corner.Separation
