module
public import Resonant.Mobile.Volume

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

lemma gradient (hr : 0 < r) (hC : 0 < C)
    (h : ∀ y ∈ closedBall x r, ContDiffAt ℝ 2 f y ∧ |f y| ≤ C ∧ r^2*|Lap f y| ≤ C) :
    r * ‖fderiv ℝ f x‖ ≤ Zoom.lip N 1 * C := by
  have he : ‖fderiv ℝ (Zoom.zoom x r f) 0‖ ≤ Zoom.lip N C := by
    apply Zoom.gradient hC
    intro y hy
    have hi : x + r • y ∈ closedBall x r := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hy)
    obtain ⟨h₁,h₂,h₃⟩ := h _ hi
    rw [Zoom.lap_zoom f x y r h₁,abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact ⟨h₁.comp (f := fun z => x+r • z) _ (by fun_prop),h₂,h₃⟩
  rw [Zoom.fd_zoom,smul_zero,add_zero,norm_smul,Real.norm_of_nonneg hr.le] at he
  exact he.trans_eq (by unfold Zoom.lip; ring)

lemma local_lap (hd : Geometry d) (hh : h ∈ Ioo (0:ℝ) 1)
    (hu : ClassicalField d (F h)) (hm : Mode d h (F h) a u)
    (ha : |a| ≤ C) (hz : ∀ x ∈ d.closed, h*|Z d F h x| ≤ C) (ht : 2*C*h ≤ 1)
    (hx : x ∈ d.closed) : (h^2)^2*|Lap u x| ≤ |u x| := by
  have he := congrArg abs (mode_eq hd hh.1 hu hm hx)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_mul] at he
  rw [sq (h^2),mul_assoc,he,← mul_assoc]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  have h₁ := mul_le_mul_of_nonneg_left (abs_sub (Z d F h x) a) hh.1.le
  have h₂ := mul_le_of_le_one_left (abs_nonneg a) hh.2.le
  rw [sq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (show h * |Z d F h x - a| ≤ 2*C by
    linarith [hz _ hx]) hh.1.le).trans (by rwa [mul_comm])

lemma mode_max (hd : Geometry d) (hh : 0 < h) (hu : ClassicalField d (F h))
    (hm : Mode d h (F h) a u) :
    ∃ x ∈ d.closed, 0 < |u x| ∧ SupLE d u |u x| ∧ Z d F h x ≤ a := by
  obtain ⟨z,hz,hn,_⟩ := Away.mode_peak hd hm
  obtain ⟨x,hx,hmax⟩ := hd.compact.exists_isMaxOn ⟨z,hz⟩ (classical_cont hm.1).abs
  have hp : 0 < |u x| := (abs_pos.mpr hn).trans_le (hmax hz)
  have he := Zoom.peak_product hd hx hm.1 (fun _ hy => hmax hy)
  have hi := mode_eq hd hh hu hm hx
  have ha : (Z d F h x - a) * u x ^ 2 ≤ 0 := by
    rw [sq,← mul_assoc,← hi,mul_assoc,mul_comm (Lap _ _)]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) he
  exact ⟨x,hx,hp,fun _ hy => hmax hy,sub_nonpos.mp (nonpos_of_mul_nonpos_left ha
    (sq_pos_of_ne_zero (abs_pos.mp hp)))⟩


end Corner.Mobile
