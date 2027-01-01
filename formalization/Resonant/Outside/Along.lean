module
public import Resonant.Outside.Segment

/-! Differentiate along the fixed-height curve. The two parts of the
displacement are estimated separately, retaining the zero-height branch
of the definition of traceError. -/
public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {c C : ℝ} {U : Field N}
variable {x y : E N} {K R : ℝ}
variable {D B θ r : ℝ} {M : ℕ}
variable {f : Field N} {e a : E N} {k : ℕ}
namespace Collar.Segment
variable {T : Collar d} {δ L t s : ℝ} (S : T.Segment e δ L h x)
include S

lemma separated (hs : s ∈ Icc 0 (L*h)) (ht : t ∈ Icc 0 (L*h)) :
    |t-s|/2 ≤ dist (T.curve x e t) (T.curve x e s) := by
  apply distance_bound S.unit (convex_Icc ..) _ hs ht
  intro z hz
  have hc := S.control z hz
  exact ⟨_,hc.diff.hasFDerivAt.comp_hasDerivAt z (T.path_deriv x e z),hc.speed⟩

lemma gap_change (hd : Geometry d) (hs : s ∈ Icc 0 (L*h)) (ht : t ∈ Icc 0 (L*h)) :
    |d.q (T.curve x e t) - d.q (T.curve x e s)| ≤ δ*|t-s| := by
  rw [← Real.norm_eq_abs]
  apply derivative_bound (p := (d.q ∘ T.X) ∘ T.path x e) (convex_Icc ..) _ hs ht
  intro z hz
  have hc := S.control z hz
  have hd' : DifferentiableAt ℝ (d.q ∘ T.X) (T.path x e z) :=
    ((hd.gap_smooth _ (subset_closure hc.inside)).differentiableAt (by simp)).comp _ hc.diff
  refine ⟨_,hd'.hasFDerivAt.comp_hasDerivAt z (T.path_deriv x e z),?_⟩
  rw [Real.norm_eq_abs]
  exact hc.gap

lemma trace_deriv (hd : Geometry d) (hm : Member d B M θ h u) (hs : s ∈ Icc 0 (L*h)) :
    ∃ w : ℝ, HasDerivAt (traceError d u (T.ρ x) ∘ T.foot x e) w s ∧
      ‖w‖ ≤ B*h^(1-θ)*2 := by
  have hc := S.control s hs
  have hi := T.local_info _ hc.tube
  have hy := hi.2.2.2.1
  have hπ : HasDerivAt (T.foot x e) (fderiv ℝ T.π (x+s • e) e) s :=
    (hi.2.2.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (line_deriv x e s)
  have ht := T.trace_diff hd hy hc.height hm.1.2.1
  refine ⟨_,ht.hasFDerivAt.comp_hasDerivAt s hπ,?_⟩
  rw [Real.norm_eq_abs]
  have hp := hm.1.1
  have hb := hm.2.1
  exact (along_trace hm hy hc.height (T.tangent hd hc.tube e)).trans
    (mul_le_mul_of_nonneg_left hc.foot (by positivity))

lemma trace_change (hd : Geometry d) (hm : Member d B M θ h u)
    (hs : s ∈ Icc 0 (L*h)) (ht : t ∈ Icc 0 (L*h)) :
    |traceError d u (T.ρ x) (T.foot x e t) - traceError d u (T.ρ x) (T.foot x e s)|
      ≤ B*h^(1-θ)*2*|t-s| := by
  rw [← Real.norm_eq_abs]
  exact derivative_bound (convex_Icc ..) (fun _ hz => S.trace_deriv hd hm hz) hs ht

lemma decompose (hs : s ∈ Icc 0 (L*h)) (u : Field N) :
    traceError d u (T.ρ x) (T.foot x e s) =
      u (T.curve x e s)-d.p (T.curve x e s)-|d.q (T.curve x e s)| :=
  trace_value (T.local_info _ (S.control s hs).tube).2.2.2.1

lemma displacement (hd : Geometry d) (hm : Member d B M θ h u)
    (hn : u x < d.p x) (ht : t ∈ Icc 0 (L*h)) :
    u (T.curve x e t)-d.p (T.curve x e t) ≤ (B*h^(1-θ)*2+δ)*t := by
  have hs : (0:ℝ) ∈ Icc 0 (L*h) := ⟨le_rfl,ht.1.trans ht.2⟩
  have he := (abs_le.mp (S.trace_change hd hm hs ht)).2
  have hg := S.gap_change hd hs ht
  rw [S.decompose ht,S.decompose hs,S.start,sub_zero,abs_of_nonneg ht.1] at he
  rw [S.start,sub_zero,abs_of_nonneg ht.1] at hg
  have h := (abs_sub_abs_le_abs_sub _ _).trans hg
  linarith only [hn,he,h]

end Collar.Segment
end Corner.Outside
