module
public import Resonant.NearZero.Sign

@[expose] public noncomputable section
namespace Corner.NearZero
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open DilateField PhaseIndex
variable {W : E k → E k} {z : E k}

def Center (W : E k → E k) (d t : ℝ) (x : E k) :=
  ‖x‖ < d/4 ∧ W x = 0 ∧ (∀ y, ‖y‖ ≤ d → W y = 0 → y = x) ∧
    FiniteInertia (fderiv ℝ W x) (if t < 0 then k else 0) 0

lemma sign_abs (ha : 0 < a) (t : ℝ) : |DilateField.sign a t| = a := by
  unfold DilateField.sign
  split <;> simp [ha.le]

lemma central (h : DilateField.Data Φ W F (base Q (DilateField.sign a t)) r ε)
    (ha : 0 < a) (hd : 0 < d) (hr : d < r) (hq : Q 0 = 0) (hQ : ContDiff ℝ ∞ Q)
    (hb : ∀ y, ‖y‖ ≤ d → ‖fderiv ℝ Q y‖ ≤ a/4)
    (he : ε < a/2*d/8) (he' : ε*(1+d^2) ≤ a/4) :
    ∃ x, Center W d t x := by
  have hh : Stable F (scalar k (DilateField.sign a t)) d (a/2) := by
    refine ⟨half_pos ha,hd,scalar_lower (sign_abs ha t),
      fun _ hx => h.smooth _ (hx.trans hr.le),?_,fun x hx => ?_⟩
    · have hm := h.small
      simp only [base,smul_zero,hq,add_zero,sub_zero] at hm
      exact hm.trans_lt he
    have hm := h.derivative x (hx.trans hr.le)
    rw [fderiv_base _ hQ] at hm
    have hp := h.nonneg
    refine (norm_sub_le_norm_sub_add_norm_sub _ (scalar k (DilateField.sign a t) +
      fderiv ℝ Q x) _).trans ?_
    rw [add_sub_cancel_left]
    have hj : ε*(1+‖x‖^2) ≤ ε*(1+d^2) := by gcongr
    linarith [hb x hx]
  obtain ⟨x,hx,hz,hu⟩ := hh.root
  refine ⟨x,hx,(eq_zero h x).mpr hz,fun y hy he₀ => hu y hy ((eq_zero h y).mp he₀),?_⟩
  obtain ⟨hs,hi⟩ := factor h (show ‖x‖ < r by linarith)
  have hj := hh.bound x (by linarith)
  apply hi
  unfold DilateField.sign at hj
  split_ifs at hj ⊢
  · exact negative hs ha hj
  · exact positive hs ha hj

lemma small_ball (ha : 0 < a) (hQ : ContDiff ℝ ∞ Q) (he : fderiv ℝ Q 0 = 0) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ x, ‖x‖ ≤ d → ‖fderiv ℝ Q x‖ ≤ a/4 := by
  have ht := (hQ.continuous_fderiv (by simp)).continuousAt (x := 0)
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp ht (a/4) (by positivity)
  filter_upwards [Azimuth.small.eventually (gt_mem_nhds hδ)] with d hd x hx
  have hi := h (show dist x 0 < δ by rw [dist_zero_right]; exact hx.trans_lt hd)
  rw [he,dist_zero_right] at hi
  exact hi.le


theorem center_plane (ha : 0 < a) (b : ℝ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {Φ : E k → ℝ} {W F : E k → E k} {r t : ℝ},
      d < r → DilateField.Data Φ W F (base (radial b) (DilateField.sign a t)) r ε →
        ∃ x, Center W d t x := by
  filter_upwards [eventually_mem_nhdsWithin,small_ball ha (smooth_radial (k := k) b)
    (deriv_zero b)] with d hd hh
  have hp : 0 < d := hd
  have he := Azimuth.small.mul_const (1+d^2)
  rw [zero_mul] at he
  filter_upwards [Azimuth.small.eventually (gt_mem_nhds (show 0 < a/2*d/8 by positivity)),
    he.eventually (Iic_mem_nhds (show 0 < a/4 by positivity))]
    with ε hε hε' Φ W F r t hr h
  exact central h ha hp hr (by simp [radial]) (smooth_radial b) hh hε hε'


end Corner.NearZero
