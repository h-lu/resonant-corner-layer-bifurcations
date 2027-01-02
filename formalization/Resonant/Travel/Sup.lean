module
public import Resonant.Travel.Mean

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

lemma Link.subset (H : Link R v S U V a δ B B' D F G r f) :
    ∀ᶠ i in R.l, tube B D r i ⊆ (B i).d.Ω := by
  filter_upwards [H.cut,H.left.label] with i hf hl
  exact band_domain (B i).ok hl (hf.lt.trans hf.stop)

lemma Link.subset' (H : Link R v S U V a δ B B' D F G r f) :
    ∀ᶠ i in R.l, tube B D r i ⊆ (B' i).d.Ω := by
  filter_upwards [H.tubes,H.symm.subset] with i he hs
  exact he ▸ hs

lemma Link.closure (H : Link R v S U V a δ B B' D F G r f) :
    ∀ᶠ i in R.l, tube B D r i ⊆ (B i).d.closed :=
  H.subset.mono fun _ hi => hi.trans subset_closure

lemma Link.closure' (H : Link R v S U V a δ B B' D F G r f) :
    ∀ᶠ i in R.l, tube B D r i ⊆ (B' i).d.closed :=
  H.subset'.mono fun _ hi => hi.trans subset_closure

abbrev difference (B : ι → Base N) (D : ι → Set (E N)) (r : ℝ) (Y W : ι → Field N) :=
  fun i => Y i - sign B D r Y W i • W i

namespace Joined
variable (H : Joined R v S U V a δ B B' D F G r f L I α β Y W)
include H

lemma inner_small : Bound R true (tube B D (r/2)) (errorField B D r f Y W) := by
  have h₁ : ∀ᶠ i in R.l, ∀ x ∈ tube B D r i, DifferentiableAt ℝ (Y i) x := by
    filter_upwards [H.left.interior,H.link.subset] with i hi he x hx
    exact (hi _ (he hx)).differentiableAt (by simp)
  have h₂ : ∀ᶠ i in R.l, ∀ x ∈ tube B D r i, DifferentiableAt ℝ (W i) x := by
    filter_upwards [H.right.interior,H.link.subset'] with i hi he x hx
    exact (hi _ (he hx)).differentiableAt (by simp)
  have hg := difference_grad h₁ h₂ (sign_poly R B D r Y W)
    (H.left.grad_poly H.link.pos H.link.fits)
    (restricted (H.right.grad_poly H.link.pos H.link.symm.fits) (H.link.tubes.mono fun _ he => he.le))
  have hr := H.link.pos
  refine mean_gain (by positivity : 0 < r/4) ?_ ?_ H.link.subset' ?_ hg H.distance
  · filter_upwards [H.link.transfer H.left,H.event] with i ht hm
    exact ht.1.continuous.continuousOn.sub (continuousOn_const.smul (classical_cont hm.2.2.1))
  · filter_upwards [H.link.left.label,H.link.fits] with i hl he x hx y hy
    exact near_strip (B i).ok hl (band_sub le_rfl hx) (by linarith)
      (by linarith [mem_closedBall.mp hy])
  filter_upwards [h₁,h₂,H.link.cut] with i hi hj hf x hx
  refine ⟨(hi x hx).sub ((hj x hx).const_smul _),?_⟩
  simp only [errorField,Pi.sub_apply,Pi.mul_apply,hf.on x (band_sub le_rfl hx),one_mul]

lemma small : Bound R true (tube B D r) (difference B D r Y W) := by
  let T := fun i => tube B D r i \ tube B D (r/2) i
  have h₁ := restricted (H.left.off (half_pos H.link.pos)) (T' := T)
    (H.link.closure.mono fun _ hi _ hx => ⟨hi hx.1,hx.2⟩)
  have h₂ := restricted (H.right.off (half_pos H.link.pos)) (T' := T) (by
    filter_upwards [H.link.closure',H.link.common] with i hi he x hx
    exact ⟨hi hx.1,by unfold band; rw [← common_tube he.2.2.2.1]; exact hx.2⟩)
  have hh : Bound R true T (difference B D r Y W) :=
    h₁.sub (h₂.mul_left (extend (sign_poly R B D r Y W) T))
  refine rapidly.mpr fun K => ?_
  filter_upwards [rapidly.mp H.inner_small K,rapidly.mp hh K,H.link.cut] with i hi hj hf x hx
  by_cases ht : x ∈ tube B D (r/2) i
  · simpa only [difference,errorField,Pi.sub_apply,Pi.mul_apply,hf.on x (band_sub le_rfl hx),
      one_mul] using hi x ht
  exact hj x ⟨hx,ht⟩

end Joined

end Corner.Travel
