module
public import Resonant.BallZero.Stability

@[expose] public noncomputable section
namespace Corner.BallZero
open Set Filter Topology Metric
open scoped Classical RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {k : ℕ} {x y : E k} {F G : E k → E k} {a b c t r ε : ℝ}
open scoped ContDiff
variable {Φ Ψ : E k → ℝ} {n m N l : ℕ} {s L K A J h d : ℝ}
open Away
variable {ι : Type} {R : Regime ι} {V : ι → E k → E k}

def Jets (R : Regime ι) (V : ι → E k → E k) (d : ℝ) :=
  ∀ K : ℝ, ∀ᶠ i in R.l, ∃ Φ, Strong Φ (R.h i ^ d) ∧
    ∀ n ≤ 3, ‖iteratedFDeriv ℝ n (V i - gradient Φ) 0‖ ≤ R.h i ^ K

def Regular (R : Regime ι) (V : ι → E k → E k) (L : ℝ) :=
  ∃ a > (0:ℝ), ∀ᶠ i in R.l, ∀ x, ‖x‖ ≤ R.h i ^ L →
    ContDiffAt ℝ ∞ (V i) x ∧ ‖iteratedFDeriv ℝ 4 (V i) x‖ ≤ a * R.h i ^ (-a)

lemma variation (hs : ∀ x, ‖x‖ ≤ r →
    ContDiffAt ℝ ∞ F x ∧ ‖iteratedFDeriv ℝ 4 F x‖ ≤ a) (hx : ‖x‖ ≤ r) :
    ‖iteratedFDeriv ℝ 3 F x - iteratedFDeriv ℝ 3 F 0‖ ≤ a*‖x‖ := by
  have hh := SpatialJet.jets (f₅ := F) (n := 3) (a := a) (convex_closedBall (0:E k) r)
    (fun _ hy => (hs _ (mem_closedBall_zero_iff.mp hy)).1)
    (fun _ hy => (hs _ (mem_closedBall_zero_iff.mp hy)).2)
    (mem_closedBall_self ((norm_nonneg _).trans hx)) (mem_closedBall_zero_iff.mpr hx)
  rwa [sub_zero] at hh

lemma roots (hs : Regular R V L) (hj : Jets R V d) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ i in R.l, ∃ x, ‖x‖ ≤ R.h i ^ T ∧ V i x = 0 := by
  obtain ⟨a,ha,hf⟩ := hs
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (0:ℝ),
    eventually_gt_atTop (a+d)] with T hL ht hd
  filter_upwards [R.scale,hf,hj (d+T*3+1),
    RankOne.shrink_bound R (lt_add_one (d+T*3)) 1 (show 0 < (1:ℝ)/16 by norm_num),
    SpatialJet.shrink R hd (show 0 < (1:ℝ)/4 by norm_num)] with i hi he hu hv hw
  obtain ⟨Φ,D,hb⟩ := hu
  have hT := Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hL
  apply D.exists_root (Real.rpow_pos_of_pos hi.1 _) (Real.rpow_pos_of_pos hi.1 _)
    (Real.rpow_le_one hi.1.le hi.2 ht) (fun _ hx => (he _ (hx.trans hT)).1)
  · intro n hn
    rw [Real.rpow_add hi.1 d, show R.h i ^ (T*3) = (R.h i ^ T)^3 by
      simpa using Real.rpow_mul_natCast hi.1.le T 3] at hv
    exact (hb _ hn).trans (by linarith)
  intro x hx
  exact (variation he (hx.trans hT)).trans
    ((mul_le_mul_of_nonneg_left hx (mul_nonneg ha.le (Real.rpow_nonneg hi.1.le _))).trans
      (hw.trans (by linarith)))

end Corner.BallZero
