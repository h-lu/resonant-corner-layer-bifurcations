module
public import Resonant.Flatten.Diagonal

/-! Local charts, with inverse identities as germs so that coefficients
can be differentiated on both sides of the boundary. -/
@[expose] public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
variable {s : ℝ} {V f : Field N} {Ω : Set (E N)} {F Φ : E N → E N}

def jac (Φ : E N → E N) (x : E N) := |(fderiv ℝ Φ x).det|

structure Chart (Ω : Set (E N)) (e : E N) (r : ℝ) (F Φ : E N → E N) : Prop where
  unit : ‖e‖ = 1
  forward : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 3 F (Φ x)
  reverse : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 3 Φ x
  right : ∀ x ∈ closedBall 0 r, F ∘ Φ =ᶠ[𝓝 x] id
  left : ∀ x ∈ closedBall 0 r, Φ ∘ F =ᶠ[𝓝 (Φ x)] id
  det : ∀ x ∈ closedBall 0 r, 1/2 ≤ jac Φ x
  inside : ∀ x ∈ ball 0 r, Φ x ∈ Ω ↔ 0 < height e x

namespace Chart
variable (c : Chart Ω e r F Φ)
include c

lemma mono (hs : s ≤ r) : Chart Ω e s F Φ :=
  ⟨c.unit,fun _ hx => c.forward _ (closedBall_subset_closedBall hs hx),
    fun _ hx => c.reverse _ (closedBall_subset_closedBall hs hx),
    fun _ hx => c.right _ (closedBall_subset_closedBall hs hx),
    fun _ hx => c.left _ (closedBall_subset_closedBall hs hx),
    fun _ hx => c.det _ (closedBall_subset_closedBall hs hx),
    fun _ hx => c.inside _ (ball_subset_ball hs hx)⟩

lemma inv (hx : x ∈ ball 0 r) : F (Φ x) = x :=
  (c.right _ (ball_subset_closedBall hx)).eq_of_nhds

lemma inj : InjOn Φ (ball 0 r) :=
  (show LeftInvOn F Φ (ball 0 r) from fun _ hx => c.inv hx).injOn

lemma F_diff (hx : x ∈ ball 0 r) : DifferentiableAt ℝ F (Φ x) :=
  (c.forward _ (ball_subset_closedBall hx)).differentiableAt (by decide)

lemma Φ_diff (hx : x ∈ ball 0 r) : DifferentiableAt ℝ Φ x :=
  (c.reverse _ (ball_subset_closedBall hx)).differentiableAt (by decide)

lemma Φ_cont : ContinuousOn Φ (ball 0 r) :=
  fun _ hx => (c.Φ_diff hx).continuousAt.continuousWithinAt

lemma maps : MapsTo Φ (upper e r : Set (E N)) Ω := fun x hx => (c.inside x hx.1).mpr hx.2

lemma d_right (hx : x ∈ ball 0 r) :
    (fderiv ℝ F (Φ x)).comp (fderiv ℝ Φ x) = ContinuousLinearMap.id ℝ _ := by
  rw [← fderiv_comp x (c.F_diff hx) (c.Φ_diff hx),
    (c.right _ (ball_subset_closedBall hx)).fderiv_eq,fderiv_id]

lemma d_left (hx : x ∈ ball 0 r) :
    (fderiv ℝ Φ x).comp (fderiv ℝ F (Φ x)) = ContinuousLinearMap.id ℝ _ := by
  have h : DifferentiableAt ℝ Φ (F (Φ x)) := (c.inv hx).symm ▸ (c.Φ_diff hx)
  have h' := fderiv_comp (Φ x) h (c.F_diff hx)
  rw [(c.left _ (ball_subset_closedBall hx)).fderiv_eq,fderiv_id,c.inv hx] at h'
  exact h'.symm

lemma d_surj (hx : x ∈ ball 0 r) : Function.Surjective (fderiv ℝ F (Φ x)) :=
  fun v => ⟨fderiv ℝ Φ x v,congrArg (fun L : E N →L[ℝ] E N => L v) (c.d_right hx)⟩

lemma d_cont : ContinuousOn (fun y => fderiv ℝ F (Φ y)) (ball 0 r) :=
  fun y hy => (((c.forward y (ball_subset_closedBall hy)).fderiv_right
    (by decide : (0 : ℕ∞ω)+1 ≤ 3)).continuousAt.comp (c.Φ_diff hy).continuousAt).continuousWithinAt

lemma d2_cont : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ F) (Φ y)) (ball 0 r) :=
  fun y hy => ((((c.forward y (ball_subset_closedBall hy)).fderiv_right
    (by decide : (1 : ℕ∞ω)+1 ≤ 3)).fderiv_right
    (by decide : (0 : ℕ∞ω)+1 ≤ 1)).continuousAt.comp (c.Φ_diff hy).continuousAt).continuousWithinAt

lemma open_image : IsOpen (Φ '' ball 0 r) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  have hh : ∀ᶠ y in 𝓝 (Φ x), F y ∈ ball 0 r :=
    (c.F_diff hx).continuousAt (isOpen_ball.mem_nhds (by rwa [c.inv hx]))
  filter_upwards [hh,c.left x (ball_subset_closedBall hx)] with y hy h
  exact ⟨F y,hy,h⟩

lemma image_upper : Φ '' (upper e r : Set (E N)) = Ω ∩ Φ '' ball 0 r := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨c.maps hx,_,hx.1,rfl⟩
  · rintro ⟨hy,x,hx,rfl⟩
    exact ⟨_,⟨hx,(c.inside _ hx).mp hy⟩,rfl⟩

end Chart
end Corner.Flatten
