module
public import Resonant.Travel.Link

@[expose] public noncomputable section
namespace Corner.Travel
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
open Physical Outside Nonlinear Folds Reduce Away Locality RankOne Mobile
variable {N : ℕ} {d e : Data N} {x y z : E N} {u w f g φ ψ : Field N}
  {U V : Refs N} {S : Set (Data N)} {v : Normal} {δ : Line}
  {i j k n : ℕ} {a b c h r s t L K C ε : ℝ}
  {ι : Type} {R : Regime ι} {B B' : ι → Base N} {D T T' : ι → Set (E N)}
  {F G : ι → Family N} {Y W : ι → Field N} {α β : ι → ℝ} {I : ι → ℕ}

lemma fixed {T : ι → Set (E N)} (hs : SmoothCompactData S)
    (hb : ∀ᶠ i in R.l, (B i).d ∈ S) (ht : ∀ᶠ i in R.l, T i ⊆ (B i).d.closed)
    (hf : Continuous f) : Bound R false T (fun _ => f) := by
  obtain ⟨C,_,h⟩ := size hs
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E N) C).exists_bound_of_continuousOn hf.continuousOn
  refine constant (abs_nonneg M) ?_
  filter_upwards [hb,ht] with i hi he x hx
  exact (hM x (mem_closedBall_zero_iff.mpr (h _ hi _ (he hx)))).trans (le_abs_self _)

lemma cross_le (f g : Field N) (x : E N) :
    |cross f g x| ≤ ‖fderiv ℝ f x‖ * ‖fderiv ℝ g x‖ := by
  have h := abs_real_inner_le_norm (gradient f x) (gradient g x)
  simp only [inner_eq,TauCeti.norm_gradient_eq_norm_fderiv] at h
  simpa only [cross,d_eq] using h

def comm (f g : Field N) (x : E N) := Lap f x * g x + 2*cross f g x

lemma comm_zero (hf : f =ᶠ[𝓝 x] fun _ => c) (g : Field N) : comm f g x = 0 := by
  rw [comm,UC.lap_congr hf]
  simp only [cross,UC.D,hf.fderiv_eq,fderiv_fun_const,
    Lap,InnerProductSpace.laplacian_const,Pi.zero_apply,zero_apply,
    zero_mul,Finset.sum_const_zero,mul_zero,add_zero]

lemma comm_eq {F : Family N} (hh : 0 < h) (hu : ClassicalField d (F h))
    (hd : Geometry d) (hf : ContDiff ℝ ∞ f) (hm : Mode d h (F h) a u) (hx : x ∈ d.closed) :
    defect d F h a (f*u) x = -(h^2 * comm f u x) := by
  rw [defect_eq _ _ hh,prod_lap (hf.contDiffAt.of_le (by simp)) (hm.1.1 _ hx),Pi.mul_apply,comm]
  linear_combination -f x * mode_eq hd hh hu hm hx

namespace Link
variable (H : Link R v S U V a δ B B' D F G r f) (M : LowMode R v S U a δ B D F α Y)
include H M

lemma middle : Bound R true (fun i => strip (B i).d (D i) (2*r) \ tube B D r i)
    (fun i => comm f (Y i)) := by
  let T := fun i => strip (B i).d (D i) (2*r) \ tube B D r i
  have hT : ∀ᶠ i in R.l, T i ⊆ (B i).d.closed := by
    filter_upwards [H.cut,H.left.label] with i hi he x hx
    exact subset_closure (strip_domain (B i).ok he hi.stop hx.1)
  have h₁ := fixed H.left.setup.data H.left.mem hT
    (UC.lap_cont (H.smooth.of_le (by simp)))
  have h₂ := fixed H.left.setup.data H.left.mem hT (H.smooth.continuous_fderiv (by simp)).norm
  have h₃ := restricted (M.off H.pos) (T' := T) (hT.mono fun _ hi _ hx => ⟨hi hx,hx.2⟩)
  have h₄ : Bound R true T (fun i => cross f (Y i)) := by
    apply Cost.of_le ((M.rim H.pos H.fits).mul_left h₂)
    exact Eventually.of_forall fun p => (cross_le f (Y p.1) p.2).trans (le_abs_self _)
  exact (h₃.mul_left h₁).add (h₄.mul_left (Cost.const _ (2:ℝ)))

lemma commutator : Bound R true (closed B) (fun i => comm f (Y i)) := by
  refine rapidly.mpr fun K => ?_
  filter_upwards [rapidly.mp (H.middle M) K,H.cut,H.left.label,R.pos]
    with i hi hf hD hp x hx
  by_cases h : x ∈ tube B D r i
  · rw [comm_zero (c := 1) (hf.one (B i).ok hD h),abs_zero]; positivity
  by_cases he : x ∈ strip (B i).d (D i) (2*r)
  · exact hi x ⟨he,h⟩
  rw [comm_zero (c := 0) (hf.off he),abs_zero]; positivity

end Link

end Corner.Travel
