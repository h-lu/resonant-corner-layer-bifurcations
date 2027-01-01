module
public import Resonant.PairRegime.Transfer

@[expose] public noncomputable section
namespace Corner.PairRegime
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
open SlowScale
variable {u : ι → Item} {z : Item}

lemma high (hc : Criterion) (hn : Numbers R a f g) :
    ∃ d > (0:ℝ), ∀ᶠ i in R.l, ∀ z : Item, z.Valid →
      a ≤ z.a → z.a ≤ 3*a → z.B = f i → z.C = g i →
      z.ε = R.h i ^ d → R.h i ^ (-d) < z.r → z.result := by
  have he := RankOne.over_iff.mp (hc (along hn))
  obtain ⟨p,hp,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and (narrow_iff.mp he)).exists
  refine ⟨p*p,by positivity,?_⟩
  filter_upwards [hh,R.pos] with i hi hu z hz h₁ h₂ h₃ h₄ h₅ h₆
  rw [Real.rpow_neg hu.le] at h₆
  exact hi z ⟨hz,h₁,h₂,h₃,h₄,h₅,h₆⟩

lemma gap_cost (hc : 0 < c) (h : ∀ᶠ i in R.l, c * R.h i ^ 8 ≤ |f i|) :
    Cost R false (fun i => (f i)⁻¹) := by
  have he := (Cost.const R c⁻¹).mul (RankOne.inv_power R 8)
  apply Cost.of_le he
  filter_upwards [h,R.pos] with i hi hp
  rw [Real.norm_eq_abs,abs_inv,Real.norm_eq_abs,
    abs_of_pos (show 0 < c⁻¹ * (R.h i ^ (8:ℝ))⁻¹ by positivity),← mul_inv]
  norm_cast
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < c * R.h i ^ 8) hi

end Corner.PairRegime
