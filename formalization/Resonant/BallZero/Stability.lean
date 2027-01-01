module
public import Resonant.BallZero.Quartic
public import Resonant.SpatialJet.Descent

@[expose] public noncomputable section
namespace Corner.BallZero
open Set Filter Topology Metric
open scoped Classical RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {k : ℕ} {x y : E k} {F G : E k → E k} {a b c t r ε : ℝ}
open scoped ContDiff
variable {Φ Ψ : E k → ℝ} {n m N l : ℕ} {s L K A J h d : ℝ}

structure Strong (Φ : E k → ℝ) (a : ℝ) : Prop extends Fourth Φ where
  degree : UnitDegree (gradient Φ)
  lower : ∀ x : E k, ‖x‖ = 1 → a ≤ ‖gradient Φ x‖

lemma positive (D : Fourth Φ)
    (ha : ∀ x, ‖x‖ = 1 → 0 < Φ x)
    (hl : ∀ x, ‖x‖ = 1 → a ≤ 4*Φ x) : Strong Φ a := by
  refine ⟨D, outward D.regular.continuous.continuousOn (fun x hx => ?_), fun x hx => (hl _ hx).trans ?_⟩
  · rw [D.euler]; linarith [ha x hx]
  rw [← D.euler]
  simpa [hx] using real_inner_le_norm (gradient Φ x) x

lemma Strong.stable (D : Strong Φ a) (hr : 0 < r)
    (hf : ∀ x, ‖x‖ ≤ r → ContDiffAt ℝ ∞ F x)
    (he : ∀ x, ‖x‖ = r → ‖F x - gradient Φ x‖ < a*r^3) :
    ∃ x, ‖x‖ ≤ r ∧ F x = 0 := by
  let G (x : E k) := (r^3)⁻¹ • F (r • x)
  have hc : ContinuousOn G (disk k) := by
    refine (continuousOn_const (c := (r^3)⁻¹)).smul (g := fun y => F (r • y)) ?_
    intro x hx
    have hh : ‖r • x‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hx)
    exact ((hf _ hh).continuousAt.comp ((continuousAt_const (y := r)).smul continuousAt_id)).continuousWithinAt
  have hg : UnitDegree G := by
    refine D.degree.near hc (fun x hx => lt_of_lt_of_le ?_ (D.lower _ hx))
    have H := he (r • x) (by rw [norm_smul,hx,Real.norm_eq_abs,abs_of_pos hr,mul_one])
    rw [D.cubic] at H
    unfold G
    rw [← inv_smul_smul₀ (show r^3 ≠ 0 by positivity) (gradient Φ x), ← smul_sub,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_lt_iff₀ (by positivity)]
    rwa [mul_comm]
  obtain ⟨x,hx,he⟩ := hg.zero
  refine ⟨r • x, ?_, (smul_eq_zero.mp he).resolve_left (by positivity)⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hx)

lemma Strong.exists_root (D : Strong Φ a) (ha : 0 < a) (hr : 0 < r) (hr' : r ≤ 1)
    (hf : ∀ x, ‖x‖ ≤ r → ContDiffAt ℝ ∞ F x)
    (hb : ∀ n ≤ 3, ‖iteratedFDeriv ℝ n (F - gradient Φ) 0‖ ≤ a*r^3/16)
    (hv : ∀ x, ‖x‖ ≤ r → ‖iteratedFDeriv ℝ 3 F x - iteratedFDeriv ℝ 3 F 0‖ ≤ a/4) :
    ∃ x, ‖x‖ ≤ r ∧ F x = 0 := by
  refine D.stable hr hf (fun x hx => ?_)
  have hc (y) (hy : ‖y‖ ≤ r) :
      ‖iteratedFDeriv ℝ 3 (F - gradient Φ) y‖ ≤ a/2 := by
    have he := hb 3 le_rfl
    have h0 : ‖(0 : E k)‖ ≤ r := by simpa using hr.le
    rw [iteratedFDeriv_sub_apply ((hf _ h0).of_le (by simp))
      (D.regular.contDiffAt.of_le (by simp))] at he
    rw [iteratedFDeriv_sub_apply ((hf _ hy).of_le (by simp))
      (D.regular.contDiffAt.of_le (by simp)), D.third]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (iteratedFDeriv ℝ 3 F 0) _).trans
      ((add_le_add (hv y hy) he).trans (by
        linarith [mul_le_of_le_one_right ha.le (pow_le_one₀ hr.le hr' (n:=3))]))
  have H := (SpatialJet.descend (F := F - gradient Φ)
    (fun y hy => (hf _ hy).sub D.regular.contDiffAt)
    (fun n hn => hb n (by omega)) hc (by positivity) (by positivity) hr' hx.le).1
  rw [Pi.sub_apply,hx] at H
  linarith [show 0 < a*r^3 by positivity]

end Corner.BallZero
