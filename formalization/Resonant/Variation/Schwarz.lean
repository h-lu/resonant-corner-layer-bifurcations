module
public import Resonant.Variation.Kernel
public import Mathlib.Analysis.Complex.Schwarz

/-! Normalization at the origin and displacement from the origin are
estimated separately. Schwarz's lemma on the squared disk bounds the
latter even when the minimum is positive. -/
@[expose] public noncomputable section
namespace Corner.Variation
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real ComplexConjugate
set_option autoImplicit false
variable {f : ℂ → ℂ} {x w : ℂ} {r R : ℝ}
variable {t a d h C : ℝ} {g : ℝ → ℂ} {F : ℝ → ℂ → ℂ}
variable {I : Set ℝ} {m : Line}
variable {ι : Type} {H : ℕ → ℝ} {S : ℕ → Set ℝ} {p b P₀ : ℝ}
    {μ : ℕ → ι → VarLevel} {M : ℕ → ι → VarMinimum}

lemma Reality.diff (h : Reality f R) : DifferentiableOn ℂ f (ball 0 R) :=
  fun z hz => (h.hol z (by simpa using hz)).differentiableAt.differentiableWithinAt

lemma odd_bound (h : Reality f R) (hz : f 0 = 0) (hc : ∀ z, ‖z‖ < R → ‖f z‖ ≤ C)
    (hx : ‖x‖ < R^2) : ‖oddQ f x‖ ≤ C/R := by
  have hm : MapsTo f (ball 0 R) (closedBall (f 0) C) := by
    rw [hz]
    intro z hu
    simpa using hc z (by simpa using hu)
  have hh {w : ℂ} (hw : ‖w‖ < R) : ‖dslope f 0 w‖ ≤ C/R :=
    Complex.norm_dslope_le_div_of_mapsTo_ball h.diff hm (by simpa using hw)
  have hu := root_small h.pos hx
  have hn : ‖-Complex.sqrt x‖ < R := by simpa using hu
  have h0 := (norm_nonneg _).trans (hh hu)
  rw [oddQ,descend,Function.comp_apply,paired,norm_div,norm_div]
  norm_num
  linarith [(norm_add_le ..).trans (add_le_add (hh hu) (hh hn))]

lemma odd_move (h : Reality f R) (hz : f 0 = 0) (hc : ∀ z, ‖z‖ < R → ‖f z‖ ≤ C)
    (hx : ‖x‖ < R^2) :
    ‖oddQ f x - oddQ f 0‖ ≤ (2*(C/R)/R^2)*‖x‖ := by
  have hm : MapsTo (oddQ f) (ball 0 (R^2)) (closedBall (oddQ f 0) (2*(C/R))) := by
    intro z hu
    rw [mem_closedBall,dist_eq_norm_sub,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (odd_bound h hz hc (by simpa using hu))
      (odd_bound h hz hc (by simpa using sq_pos_of_pos h.pos)))
  rw [← dist_eq_norm_sub,← dist_zero_right x]
  exact Complex.dist_le_div_mul_dist_of_mapsTo_ball h.odd.diff hm (by simpa using hx)

lemma odd_change {g : ℂ → ℂ} (h : Reality f R) (h' : Reality g R)
    (hz : f 0 = 0) (hz' : g 0 = 0) (hc : ∀ z, ‖z‖ < R → ‖f z - g z‖ ≤ C) :
    ‖oddQ f 0 - oddQ g 0‖ ≤ C/R := by
  have hh : Reality (fun z => f z - g z) R :=
    ⟨h.pos, fun z hu => (h.hol z hu).sub (h'.hol z hu),
      fun z hu => by rw [h.sym z hu,h'.sym z hu,star_sub]⟩
  have he := odd_bound hh (by simp [hz,hz']) hc
    (x := 0) (by simpa using sq_pos_of_pos h.pos)
  have h₀ : ‖(0:ℂ)‖ < R := by simpa using h.pos
  rw [odd_zero,deriv_fun_sub (h.hol _ h₀).differentiableAt
    (h'.hol _ h₀).differentiableAt,sub_div] at he
  rw [odd_zero,odd_zero]
  exact he

lemma real_at (hd : DiskAt F m t R) (hr : 0 < R) : Reality (F t) R :=
  ⟨hr,fun z hz => (hd.2.2 z hz).1,fun z hz => (hd.2.2 z hz).2.2⟩

lemma diff_estimate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → E}
    (hr : 0 < r) (ht : |t| ≤ r) (hs : ∀ s, |s| ≤ r → ContDiffAt ℝ ∞ u s)
    (hb : ∀ s, |s| ≤ r → ‖deriv u s‖ ≤ C) : ‖u t - u 0‖ ≤ C * |t| := by
  rw [← Real.norm_eq_abs t,← sub_zero t]
  simpa only [sub_zero] using (convex_closedBall (0:ℝ) r).norm_image_sub_le_of_norm_deriv_le
    (f := u) (𝕜 := ℝ) (fun s hs' => (hs s (by simpa using hs')).differentiableAt (by simp))
    (fun s hs' => hb s (by simpa using hs')) (mem_closedBall_self hr.le)
    (y := t) (by simpa using ht)

lemma factor_close {B D ε : ℝ}
    (hr : 0 < r) (hR : 0 < R) (ht : |t| ≤ r)
    (hd : ∀ s, |s| ≤ r → DiskAt F m s R)
    (hm : |m t| < R^2) (hB : ∀ z, ‖z‖ < R → ‖F t z‖ ≤ B)
    (hD : ∀ s, |s| ≤ r → ∀ z, ‖z‖ < R → ‖deriv (fun u => F u z) s‖ ≤ D)
    (he : ‖deriv (F 0) 0 - 2‖ ≤ ε) :
    ‖factor F m t - 1‖ ≤ (2*(B/R)/R^2)*|m t| + D*|t|/R + ε/2 := by
  have h0 := hd 0 (by simpa using hr.le)
  have h1 := hd t ht
  have p₀ := real_at h0 hR
  have p₁ := real_at h1 hR
  have hmov := odd_move (x := -(m t : ℂ)) p₁ h1.2.1 hB (by simpa using hm)
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs] at hmov
  have hch := odd_change (C := D*|t|) p₁ p₀ h1.2.1 h0.2.1 fun z hz =>
    diff_estimate hr ht (fun s hs => ((hd s hs).2.2 z hz).2.1) (fun s hs => hD s hs z hz)
  have h00 : ‖oddQ (F 0) 0 - 1‖ ≤ ε/2 := by
    rw [odd_zero,show deriv (F 0) 0 / 2 - 1 = (deriv (F 0) 0 - 2) / 2 by ring,norm_div]
    norm_num; linarith
  exact (norm_sub_le_norm_sub_add_norm_sub _ (oddQ (F 0) 0) _).trans (add_le_add
    ((norm_sub_le_norm_sub_add_norm_sub _ (oddQ (F t) 0) _).trans (add_le_add hmov hch)) h00)

end Corner.Variation
