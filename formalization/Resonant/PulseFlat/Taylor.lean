module
public import Resonant.PulseBatch.Estimates
public import Resonant.PulseScale.Mask
public import Resonant.Away.Directional

@[expose] public noncomputable section
namespace Corner.PulseFlat
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : PulseBatch.Letter N} {e : ι}
open Outside Physical
variable {d : Data N} {T : Collar d} {P Q : ι → Field N} {D : Set (E N)}
  {m : ℕ} {U V : Family N} {χ : Line}

/-- The same constant works for every point of a ball when all jets at its
center vanish. Only the derivative at the order being requested is bounded. -/
lemma power_bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {P : E N → Y}
    (hc : 0 ≤ C) (hr : 0 ≤ r) (hp : ∀ z ∈ closedBall y r, ContDiffAt ℝ ∞ P z)
    (hz : ∀ j, iteratedFDeriv ℝ j P y = 0)
    (hb : ∀ z ∈ closedBall y r, ‖iteratedFDeriv ℝ m P z‖ ≤ C)
    (hx : x ∈ closedBall y r) : ‖P x‖ ≤ C * r^m := by
  induction m generalizing x Y with
  | zero => simpa only [pow_zero,mul_one,norm_iteratedFDeriv_zero] using hb x hx
  | succ m ih =>
    have h₀ : P y = 0 := by
      rw [← norm_eq_zero,← norm_iteratedFDeriv_zero (𝕜 := ℝ),hz,norm_zero]
    have hd (z) (hh : z ∈ closedBall y r) : ‖fderiv ℝ P z‖ ≤ C * r^m :=
      ih (P := fderiv ℝ P) (fun w hw => (hp w hw).fderiv_right (by simp))
        (fun j => by rw [← norm_eq_zero,norm_iteratedFDeriv_fderiv,hz,norm_zero])
        (fun w hw => by rw [norm_iteratedFDeriv_fderiv]; exact hb w hw) hh
    have he := (convex_closedBall y r).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := P) (C := C * r^m)
      (fun z hz => (hp z hz).differentiableAt (by simp)) hd (mem_closedBall_self hr) hx
    rw [h₀,sub_zero] at he
    rw [pow_succ,← mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left
      (by simpa only [mem_closedBall,dist_eq_norm] using hx) (by positivity))

structure Flat (d : Data N) (P : ι → Field N) : Prop where
  reg : ∀ e, Smooth d.closed (P e)
  vanish : ∀ e, ∀ y ∈ d.surface, ∀ k, iteratedFDeriv ℝ k (P e) y = 0
  bound : ∀ k, ∃ C > 0, ∀ e, ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k (P e) x‖ ≤ C

lemma Flat.rates (hp : Flat d P) (hd : Geometry d) (T : Collar d) (m : ℕ) :
    ∃ C > 0, ∀ e, ∀ x ∈ region T, |P e x| ≤ C * |T.ρ x|^m := by
  obtain ⟨C,hC,hb⟩ := hp.bound m
  refine ⟨C,hC,fun e x hx => ?_⟩
  have hy := foot_mem hx
  have hu := (T.local_info x hx).2.2.2.2
  have hs : closedBall (T.π x) |T.ρ x| ⊆ d.closed := by
    intro z hz
    have he := (infDist_le_dist_of_mem (x := z) hy).trans (mem_closedBall.mp hz)
    exact subset_closure (T.local_info _ ((he.trans_eq hu.2.1).trans_lt hx)).1
  have he : x ∈ closedBall (T.π x) |T.ρ x| :=
    mem_closedBall.mpr ((congrArg (dist · (T.π x)) hu.1).trans (tube_distance hd hy _)).le
  exact power_bound hC.le (abs_nonneg _) (fun z hz => hp.reg e z (hs hz)) (hp.vanish e _ hy)
    (fun z hz => hb e z (hs hz)) he

lemma Flat.dir (hp : Flat d P) (i : Fin N) : Flat d (fun e => Away.dir (P e) i) := by
  refine ⟨fun e => Away.dir_smooth (hp.reg e) _,fun e y hy k => ?_,fun k => ?_⟩
  · apply norm_le_zero_iff.mp
    exact (Away.dir_norm (hp.reg e _ hy.1) k i).trans (by rw [hp.vanish e _ hy,norm_zero,mul_zero])
  obtain ⟨C,hC,hb⟩ := hp.bound (k+1)
  let L : (E N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (standard i)
  exact ⟨‖L‖*C+1,by positivity,fun e x hx => (Away.dir_norm (hp.reg e x hx) k i).trans
    ((mul_le_mul_of_nonneg_left (hb e x hx) (norm_nonneg L)).trans
      (le_add_of_nonneg_right zero_le_one))⟩


end Corner.PulseFlat
