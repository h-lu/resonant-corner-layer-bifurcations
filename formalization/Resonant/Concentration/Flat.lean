module
public import Resonant.Concentration.Tangent

@[expose] public noncomputable section
namespace Corner.Concentration
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {n : ℕ} {z u w : E N} {a b M R K L t ε : ℝ} {S : Set (E N)}
    {f g φ : Field N} {U : Family N}
open Physical Counting
variable {c A B : ℝ}
open Outside Virial RefBuild
variable {T : Collar d} {v : Normal} {D : Set (E N)}
open Zoom Flatten
variable {ι : Type} {𝓕 : Ultrafilter ι} {b₀ X : ι → E N}
    {H eig : ι → ℝ} {ψ : ι → Field N} {w₀ : E N}
variable (P : Blowup 𝓕 d v D U T b₀ X H eig ψ y w₀ M R L)
include P

lemma Blowup.no_ball (z : E N) (hr : 0 < r) (ha : 0 < a)
    (hl : ∀ᶠ i in 𝓕, ∀ x ∈ closedBall z r, a*ψ i (X i)^2 ≤
      side T (H i) (ψ i) (X i+H i • x)) : False := by
  let S := closedBall z r
  have hp : 0 < volume.real S := (measureReal_ball_pos volume z hr).trans_le
    (measureReal_mono ball_subset_closedBall (isCompact_closedBall z r).measure_lt_top.ne)
  have hb : ∀ x ∈ S, ‖x‖ ≤ r+‖z‖ := by
    intro x hx
    have hx' := mem_closedBall.mp hx
    rw [dist_eq_norm] at hx'
    linarith [norm_sub_norm_le x z]
  have he := (P.vanish.const_mul L).const_mul (cost N (r+‖z‖) ^ 2)
  rw [mul_zero,mul_zero] at he
  obtain ⟨i,h₁,h₂,h₃⟩ := (P.chosen.and (hl.and
    (he.eventually (Iio_mem_nhds (mul_pos hp ha))))).exists
  have hv := h₁.local_bound.integral (side_nonneg T (H i) (ψ i)) (isCompact_closedBall _ _) hb h₂
  have ht : cost N (r+‖z‖)^2 * (L * noise (side T (H i) (ψ i)) (H i)) < volume.real S*a := h₃
  have hk := mul_lt_mul_of_pos_right ht (sq_pos_of_ne_zero h₁.value)
  unfold S at *
  linarith only [hv,hk]

lemma Blowup.tangent_zero (z : E N) :
    proj (d.normal y) (gradient (limF 𝓕 (magnify b₀ X H ψ)) z) = 0 := by
  by_contra hn
  obtain ⟨a,ha,ht⟩ := exists_between (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))
  have hs := ((P.slope z).norm.pow 2).eventually (Ioi_mem_nhds ht)
  have hp := (P.place z).eventually (neighborhood P.geom P.view.base)
  obtain ⟨I,hI,S,hS,he⟩ := mem_prod_iff.mp (hs.and hp)
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hS
  apply P.no_ball (z-w₀) hr ha
  filter_upwards [P.view.pos,P.chosen,hI] with i hh hi hi' x hx
  obtain ⟨hk,hg⟩ := he (show (i,x) ∈ I ×ˢ S from ⟨hi',hb hx⟩)
  change a < ‖localSlope T b₀ X H ψ (i,x)‖ ^ 2 at hk
  rw [slope_sq _ hh hg] at hk
  exact (lt_div_iff₀ (sq_pos_of_ne_zero hi.value)).mp hk |>.le

lemma Blowup.flat : FlatAlong (d.normal y) (limF 𝓕 (magnify b₀ X H ψ)) := by
  intro j x
  have he := congrArg (fun u => ⟪u,standard j⟫) (P.tangent_zero x)
  rw [proj_eq,height_eq] at he
  simp only [inner_sub_left,real_inner_smul_left,inner_zero_left] at he
  change fderiv ℝ (limF 𝓕 (magnify b₀ X H ψ)) x (proj (d.normal y) (standard j)) = 0
  rw [← inner_gradient_left,proj_eq,height_eq,inner_sub_right,real_inner_smul_right,
    real_inner_comm (d.normal y) (gradient _ _),mul_comm]
  exact he

end Corner.Concentration
