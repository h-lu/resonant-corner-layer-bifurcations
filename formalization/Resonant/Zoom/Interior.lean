module
public import Resonant.Zoom.Mirror

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


def lip (N : ℕ) (C : ℝ) := 2*C + 4*((2*N+1)*C)

lemma two_point {C : ℝ} (hc : 0 < C)
    (hf : ∀ x ∈ closedBall (0 : E N) 1, ContDiffAt ℝ 2 f x ∧
      |f x| ≤ C ∧ |Lap f x| ≤ C)
    (hx : x ∈ closedBall (0 : E N) 1) (hy : y ∈ closedBall (0 : E N) 1) :
    f x - f y ≤ 2*C*‖x‖^2 + 2*C*‖y‖^2 + (2*N+1)*C * parabola (dist x y) := by
  let b := closedBall (0 : E N) 1
  let p : Field N := fun z => 2*C*‖z‖^2
  let A := (2*(N:ℝ)+1)*C
  have hA : 0 < A := by unfold A; positivity
  have hp : ContDiff ℝ 2 p :=
    contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have hi : ContinuousOn f b := fun _ h => (hf _ h).1.continuousAt.continuousWithinAt
  let T := target (f-p) (f+p) A
  have hT : ContinuousOn T (b ×ˢ b) :=
    (((hi.sub hp.continuous.continuousOn).comp continuousOn_fst (mapsTo_fst_prod ..)).sub
      ((hi.add hp.continuous.continuousOn).comp continuousOn_snd (mapsTo_snd_prod ..))).sub
        (show Continuous (fun z : E N × E N => A*parabola (dist z.1 z.2)) by
          unfold parabola; fun_prop).continuousOn
  have hb : IsCompact b := isCompact_closedBall .. 
  obtain ⟨⟨z,w⟩,⟨hz,hw⟩,hm⟩ := (hb.prod hb).exists_isMaxOn ⟨(x,y),hx,hy⟩ hT
  have h0 : T (z,w) ≤ 0 := by
    by_contra! h
    have h1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have h2 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
    have hs : dist z w ≤ 2 := by
      rw [dist_eq_norm]; linarith [norm_sub_le z w]
    have hP : 0 ≤ A*parabola (dist z w) := mul_nonneg hA.le (by
      unfold parabola; nlinarith [dist_nonneg (x := z) (y := w)])
    change 0 < f z - 2*C*‖z‖^2 - (f w + 2*C*‖w‖^2) - A*parabola (dist z w) at h
    have hb' : 2*C*‖z‖^2 + 2*C*‖w‖^2 < 2*C := by
      linarith [(abs_le.mp (hf _ hz).2.1).2,(abs_le.mp (hf _ hw).2.1).1]
    have hz' : z ∈ ball (0 : E N) 1 := mem_ball_zero_iff.mpr (h1.lt_of_ne fun e => by
      rw [e,one_pow,mul_one] at hb'; linarith [show 0 ≤ 2*C*‖w‖^2 by positivity])
    have hw' : w ∈ ball (0 : E N) 1 := mem_ball_zero_iff.mpr (h2.lt_of_ne fun e => by
      rw [e,one_pow,mul_one] at hb'; linarith [show 0 ≤ 2*C*‖z‖^2 by positivity])
    have hne : z ≠ w := by
      rintro rfl
      linarith [show 0 ≤ 2*C*‖z‖^2 by positivity]
    have hl : IsLocalMax T (z,w) :=
      hm.isLocalMax (prod_mem_nhds (closedBall_mem_nhds_of_mem hz') (closedBall_mem_nhds_of_mem hw'))
    obtain ⟨hZ,_,hZ'⟩ := hf _ hz
    obtain ⟨hW,_,hW'⟩ := hf _ hw
    have ha := mirror_max hl hne (hZ.sub hp.contDiffAt) (hW.add hp.contDiffAt)
    have he (a : E N) : Lap p a = 2*C*(2*N) :=
      (lap_mul (2*C) (contDiff_id.norm_sq ℝ).contDiffAt).trans (by simp [lap_norm2])
    have hq : Lap (f-p) z = Lap f z - Lap p z := hZ.laplacian_sub hp.contDiffAt
    have hr : Lap (f+p) w = Lap f w + Lap p w := hW.laplacian_add hp.contDiffAt
    rw [hq,hr,he,he] at ha
    unfold A at ha
    nlinarith [(abs_le.mp hZ').1,(abs_le.mp hW').2,show 0 ≤ N*C by positivity]
  have ht := (hm (show (x,y) ∈ b ×ˢ b from ⟨hx,hy⟩)).trans h0
  change f x - 2*C*‖x‖^2 - (f y + 2*C*‖y‖^2) - (2*N+1)*C*parabola (dist x y) ≤ 0 at ht
  linarith

lemma gradient_zero {C : ℝ} (hc : 0 < C)
    (hf : ∀ x ∈ closedBall (0 : E N) 1, ContDiffAt ℝ 2 f x ∧
      |f x| ≤ C ∧ |Lap f x| ≤ C) : ‖fderiv ℝ f 0‖ ≤ lip N C := by
  apply norm_fderiv_le_of_lip' ℝ (by unfold lip; positivity)
  filter_upwards [closedBall_mem_nhds (0 : E N) zero_lt_one] with z hz
  have h0 := mem_closedBall_self (x := (0:E N)) zero_le_one
  have h1 := two_point hc hf hz h0
  have h2 := two_point hc hf h0 hz
  simp only [norm_zero,dist_zero_right,dist_zero_left,parabola] at h1 h2
  rw [Real.norm_eq_abs,sub_zero,abs_le,lip]
  have ha : 0 ≤ (2*N+1)*C*‖z‖^2 := by positivity
  have hb : 2*C*‖z‖^2 ≤ 2*C*‖z‖ :=
    mul_le_mul_of_nonneg_left (by nlinarith [mem_closedBall_zero_iff.mp hz,norm_nonneg z])
      (by positivity)
  constructor <;> linarith

lemma gradient {C : ℝ} (hc : 0 < C)
    (hf : ∀ y ∈ closedBall x 1, ContDiffAt ℝ 2 f y ∧ |f y| ≤ C ∧ |Lap f y| ≤ C) :
    ‖fderiv ℝ f x‖ ≤ lip N C := by
  have he := gradient_zero (f := fun z => f (x+z)) hc (by
    intro z hz
    obtain ⟨hr,ha,hb⟩ := hf (x+z) (by simpa [mem_closedBall,dist_eq_norm] using hz)
    rw [lap_translate]
    exact ⟨hr.comp _ (contDiffAt_const.add contDiffAt_id),ha,hb⟩)
  simpa only [fderiv_comp_add_left,add_zero] using he

end Corner.Zoom

