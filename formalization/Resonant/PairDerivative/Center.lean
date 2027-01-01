module
public import Resonant.PairDerivative.Lipschitz

@[expose] public noncomputable section
namespace Corner.PairDerivative
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open Away Isolate
variable {ι κ : Type} {R : Regime ι} {S : Regime κ} {f g q : ι → ℝ}
  {v₀ : ι → E k} {b₀ : Bool} {i₀ : κ → ι}
open SlowScale PairRegime
variable {u : ι → Item} {z : Item}
variable {ξ η : E 4} {X Y : ι → E 4} {v : Item}

lemma central (h : PairRegime.Family R u) : ∀ᶠ i in R.l, ∃ x : E 4,
    NearZero.Center (u i).W (R.h i) (u i).t x := by
  have hp := h.valid.mono fun _ hi => hi.pos
  have h₁ := (((slow h).mul (self_slow R)).mul h.ai).small (show (0:ℝ) < 1/4 by norm_num)
  have h₂ := slow_bound (show (0:ℝ) < 1/16 by positivity) (h.error.mul h.ai.cost)
  have h₃ := flat_zero (h.error.mul h.ai.cost)
  filter_upwards [h.valid,h.large (self_slow _),R.scale,h₁,h₂,h₃.eventually (gt_mem_nhds
    (show (0:ℝ)<1/8 by norm_num))] with i hi hr hs hb he he'
  have ha := hi.pos
  have hf := hi.data.nonneg
  refine NearZero.central hi.data ha hs.1 hr (PairCubic.zero ..) (regular (u i))
    (fun y hy => (origin _ hy).trans ?_) ?_ ?_
  · rw [← mul_assoc,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ ha] at hb
    linarith
  · rw [abs_of_nonneg (mul_nonneg hf (inv_pos.mpr ha).le),← div_eq_mul_inv,div_lt_iff₀ ha] at he
    linarith
  · rw [← div_eq_mul_inv,div_lt_iff₀ ha] at he'
    linarith [mul_le_mul_of_nonneg_left (pow_le_one₀ hs.1.le hs.2 (n := 2)) hf]

lemma central_root (h : PairRegime.Family R u) :
    ∀ᶠ i in R.l, ∃ x ∈ EndCriteria.roots (u i).W (u i).r,
      NearZero.Center (u i).W (R.h i) (u i).t x := by
  filter_upwards [central h,h.large (self_slow _),R.pos] with i hh hi hp
  obtain ⟨x,hx⟩ := hh
  exact ⟨x,⟨by linarith [hx.1],hx.2.1⟩,hx⟩

end Corner.PairDerivative
