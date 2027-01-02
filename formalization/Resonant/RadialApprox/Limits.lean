module
public import Resonant.RadialApprox.Shapes

@[expose] public noncomputable section
namespace Corner.RadialApprox
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n k : ℕ} {v : Normal} {R : Family N} {a b c s r t h : ℝ}
  {i j : Bool} {f g u w : Line} {U V W : ℝ → Line} {K S : Set ℝ}
open Velocity
open ShellPolar ShellRadial RadialGround
open ShellInvariant ScaledLine
variable {D : Built v (0 : Field N) R} {χ η : Line} {L μ ν δ M : ℝ}

lemma curvature_track (N : ℕ) :
    Tracks false zone (fun h s => curvature N (h*s)) (fun _ => (N:ℝ)-1) := by
  have hs : ∀ t ∈ zone, ContDiffAt ℝ 1 (curvature N) t :=
    fun _ ht => contDiffAt_const.div (contDiffAt_const.add contDiffAt_id) (zone_pos ht).ne'
  simpa only [curvature,add_zero,div_one] using!
    Tracks.slow isCompact_Icc (by norm_num [zone]) hs

lemma angular_track :
    Tracks false zone (fun h s => angularSlope (h*s)) (fun _ => -2) := by
  have hs : ∀ t ∈ zone, ContDiffAt ℝ 1 angularSlope t := by
    intro t ht
    exact (contDiffAt_const.add contDiffAt_id).neg.div
      ((contDiffAt_const.add contDiffAt_id).pow 2) (pow_ne_zero _ (zone_pos ht).ne')
  simpa only [angularSlope,add_zero,one_pow,div_one] using!
    Tracks.slow isCompact_Icc (by norm_num [zone]) hs

lemma slope_track (hN : 2 ≤ N) (hv : Calibrated v) (D : Built v (0 : Field N) R) :
    Tracks false zone (slope v R) (fun s => 2 * firstLine D s) := by
  have hs : ∀ t ∈ zone, ContDiffAt ℝ 1 (fun r : ℝ => 2/(1+r)) t :=
    fun _ ht => contDiffAt_const.div (contDiffAt_const.add contDiffAt_id) (zone_pos ht).ne'
  let F := fun h s : ℝ => (2/(1+h*s))*firstLine D s
  have hF : Tracks false zone F (fun s => 2 * firstLine D s) := by
    simpa only [F,add_zero,div_one,Bool.false_or] using!
      (Tracks.slow isCompact_Icc (by norm_num [zone]) hs).mul
        (Tracks.poly (line_smooth hN D).continuous (line_growth hN D) zone)
  have hE : Tracks false zone (fun h s => slope v R h s - F h s) (fun _ => 0) := by
    obtain ⟨c,hc,he⟩ := potential_jet hN hv D
    apply Tracks.to_const continuous_const (PolynomialGrowth.const _)
    refine ⟨_,Major.const hc.le,?_⟩
    filter_upwards [he,self_mem_nhdsWithin] with h he hh s hs
    change 0 < h at hh
    have hc' := he _ (abs_le.mpr hs)
    rw [mul_div_cancel_left₀ _ hh.ne'] at hc'
    unfold slope F
    rw [sub_zero,show ∀ a b d t : ℝ, (a-2*b)/h - (2/t)*d =
        (a-2*(b+h*(t⁻¹*d)))/h by
      intros; rw [div_eq_mul_inv 2]; field_simp; ring,
      abs_div,abs_of_pos hh,div_le_iff₀ hh]
    linarith only [hc']
  simpa only [sub_add_cancel,zero_add] using! hE.add hF

lemma cutoff_slope (hc : Cut χ (1/5)) :
    Tracks false zone (fun h s => deriv χ (h*s)) (fun _ => 0) := by
  have he : χ =ᶠ[𝓝 0] fun _ => 1 := hc.2.2.1
  simpa only [he.deriv_eq,deriv_const] using! slow_track (smooth_deriv hc.2.1)

lemma angular_follows (hv : Calibrated v) (hc : Cut χ (1/5)) :
    Follows (angularError v χ) (fun s => -2*s*v.φ s) := by
  constructor
  · have h₁ := angular_track.mul (Tracks.poly (f := id) continuous_id PolynomialGrowth.identity zone)
    have h₂ := (cutoff_track hc).mul (Tracks.exp hv.smooth.continuous hv.tail.value zone)
    have hs : Tracks true zone (fun h s => angularSlope (h*s)*s*(χ (h*s)*v.φ s))
        (fun s => -2*s*v.φ s) := by
      simpa only [id_eq,one_mul,Bool.false_or] using! h₁.mul h₂
    refine Tracks.extend (K := zone) (a := 1/5) (hs.congr ?_) (by norm_num)
      Ioo_subset_Icc_self ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh s ht
      exact angular_pull hh ht v χ
    refine Eventually.of_forall fun h s hs => ?_
    have he := trial_zero hc v h (r := 1+h*s) (by rwa [add_sub_cancel_left])
    simp [pull,angularError,he.eq_of_nhds]
  refine Eventually.of_forall fun h => ?_
  exact (((continuousOn_const.div (continuousOn_id.pow 2) (fun _ ht =>
    pow_ne_zero _ (band_pos ht).ne')).sub continuousOn_const).div_const h).mul
      (trial_profile hv hc h).cont

def oddPart (D : Built v (0 : Field N) R) : Line :=
  fun s => 2 * firstLine D s * v.φ s - ((N:ℝ)-1) * deriv v.φ s

lemma normal_follows (hN : 2 ≤ N) (hv : Calibrated v) (D : Built v (0 : Field N) R)
    (hc : Cut χ (1/5)) : Follows (normalError v R χ) (oddPart D) := by
  constructor
  · have h₀ := cutoff_track hc
    have h₁ := cutoff_slope hc
    have h₂ := slow_track (smooth_deriv (smooth_deriv hc.2.1))
    have h₃ := curvature_track N
    have h₄ := ((slope_track hN hv D).mul h₀).sub
      ((Tracks.scale zone).mul (h₂.add (h₃.mul h₁)))
    have h₅ := ((Tracks.const 2 zone).mul h₁).add (h₃.mul h₀)
    have h₆ := h₄.mul (Tracks.exp hv.smooth.continuous hv.tail.value zone)
    have h₇ := h₅.mul (Tracks.exp (smooth_deriv hv.smooth).continuous hv.tail.slope zone)
    refine Tracks.extend (K := zone) (a := 1/5) ?_ (by norm_num)
      Ioo_subset_Icc_self (Eventually.of_forall fun h s h' => (errors_zero hc v R h s h').1)
    have ht := (h₆.sub h₇).congr (V := fun h => pull h (normalError v R χ h))
      (show ∀ᶠ h in 𝓝[>] (0:ℝ), _ from
        eventually_mem_nhdsWithin.mono fun h hh s _ => normal_pull hv hc hh R s)
    simpa only [oddPart,mul_zero,zero_mul,zero_add,mul_one,sub_zero,Bool.false_or] using! ht
  filter_upwards [radial_potential hN hv D] with h hh
  have ht := trial_profile hv hc h
  exact ((op_cont hh.2 ht N h 0).add (continuousOn_const.mul ht.cont)).div_const h

end Corner.RadialApprox
