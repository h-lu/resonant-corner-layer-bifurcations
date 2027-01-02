module
public import Resonant.Mobile.Gradient

@[expose] public noncomputable section
namespace Corner.Mobile
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d e : Data N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Data N)} {U V : Refs N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K ε : ℝ}
  {Y : Directions N} {A : Corner.Jets N} {χ χb δ : Line} {Φ Ψ : E N → E N}
open Physical Outside Locality Nonlinear Folds Reduce
variable {B B' : Base N} {F G : Family N} {C M : ℝ}

lemma around (hh : h ∈ Ioo (0:ℝ) 1) (hl : Zoom.lip N 1*h ≤ 1/2)
    (hu : ClassicalField d u) (hx : closedBall x (h^3+h^2) ⊆ d.Ω)
    (hs : 0 < M) (hm : SupLE d u M) (he : M = |u x|)
    (hΔ : ∀ x ∈ d.closed, (h^2)^2 * |Lap u x| ≤ |u x|) :
    ∀ y ∈ ball x (h^3), M/2 ≤ |u y| := by
  have hp := hh.1
  have hi (z) (hz : z ∈ closedBall x (h^3)) : closedBall z (h^2) ⊆ d.closed :=
    fun w hw => subset_closure (hx (mem_closedBall.mpr (by
      linarith [mem_closedBall.mp hz,mem_closedBall.mp hw,dist_triangle w z x])))
  have hs' (z) (hz : z ∈ closedBall x (h^3)) : z ∈ d.closed :=
    hi _ hz (mem_closedBall_self (sq_nonneg _))
  have hg (z) (hz : z ∈ closedBall x (h^3)) : ‖fderiv ℝ u z‖ ≤ Zoom.lip N 1*M / h^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact gradient (by positivity) hs fun w hw =>
      ⟨hu.1 _ (hi _ hz hw),hm _ (hi _ hz hw),(hΔ _ (hi _ hz hw)).trans (hm _ (hi _ hz hw))⟩
  intro y hy
  have hb := (convex_closedBall x (h^3)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hu.1 _ (hs' _ hz)).differentiableAt (by decide)) hg
    (mem_closedBall_self (by positivity)) (ball_subset_closedBall hy)
  have hk : 0 < Zoom.lip N 1 := by unfold Zoom.lip; positivity
  rw [← dist_eq_norm y x,Real.norm_eq_abs] at hb
  have h₀ : |u y - u x| ≤ M/2 := by
    refine hb.trans ((mul_le_mul_of_nonneg_left (mem_ball.mp hy).le (by positivity)).trans ?_)
    rw [pow_succ h 2,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hl hs.le]
  linarith [abs_sub_abs_le_abs_sub (u x) (u y),abs_sub_comm (u y) (u x)]

lemma maximum (hh : h ∈ Ioo (0:ℝ) 1) (hl : Zoom.lip N 1*h ≤ 1/2)
    (hu : ClassicalField B.d (F h)) (hm : Mode B.d h (F h) a u)
    (ha : |a| ≤ C) (hz : ∀ x ∈ B.d.closed, h*|Z B.d F h x| ≤ C) (ht : 2*C*h ≤ 1)
    (hx : ∀ x ∈ B.d.closed, Z B.d F h x ≤ a → closedBall x (h^3+h^2) ⊆ B.d.Ω) :
    SupLE B.d u (2 / (h^(3*N)*Real.sqrt (omega N))) := by
  obtain ⟨x,h₀,h₁,h₂,h₃⟩ := mode_max B.ok hh.1 hu hm
  have he := around hh hl hm.1 (hx x h₀ h₃) h₁ h₂ rfl
    (fun _ hi => local_lap B.ok hh hu hm ha hz ht hi)
  have hi : ball x (h^3) ⊆ B.d.Ω := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (le_add_of_nonneg_right (sq_nonneg h)))).trans (hx x h₀ h₃)
  have hp := hh.1
  have hv : ‖emb B (sample B u)‖ = 1 := by
    have hh' := sample_unit B hm
    rw [pair_self] at hh'
    nlinarith [norm_nonneg (emb B (sample B u))]
  have hh' := Away.mean_estimate (u := sample B u) (a := |u x|/2) (pow_pos hp 3)
    (pow_le_one₀ hp.le hh.2.le) hi (fun z hz => by
      have hz' := subset_closure (hi hz)
      rw [extn_eq _ hz',← read_sample B (classical_cont hm.1) ⟨z,hz'⟩]
      exact he _ hz)
  rw [hv,← pow_mul] at hh'
  intro z hz
  refine (h₂ _ hz).trans ?_
  rw [div_eq_mul_inv 1] at hh'
  rw [div_eq_mul_inv]
  linarith


end Corner.Mobile
