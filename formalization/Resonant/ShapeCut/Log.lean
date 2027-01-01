module
public import Resonant.ShapeCut.Bound

@[expose] public noncomputable section
namespace Corner.ShapeCut
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE ShapeDefect Sample Gauge
variable {S : ℕ → Profile} {θ : Line} {α : ℕ → ℝ} {z : ℝ}
  {ι : Type} {I : Set ℝ}

lemma small (hu : 0 < u) :
    Tendsto (fun h : ℝ => h^u*(1+2*Rlog h)) (𝓝[>] 0) (𝓝 0) := by
  have hh : Tendsto (fun h : ℝ => h^u) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hu.ne'] using
      (show Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).rpow_const
        (p := u) (.inr hu.le)
  have he := ((tendsto_log_mul_rpow_nhdsGT_zero (half_pos hu)).pow 2).const_mul 2
  norm_num at he
  have ht := hh.add he
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hp
  change 0 < h at hp
  rw [Rlog,one_div,Real.log_inv,neg_sq,mul_pow,← Real.rpow_mul_natCast hp.le,
    Nat.cast_ofNat,div_mul_cancel₀ _ two_ne_zero]
  ring

def half (j : ℕ) : ℝ := ((j:ℝ)+1)/2

lemma suppression (j : ℕ) (C : ℝ) :
    Tendsto (fun h : ℝ => C * h^(half j) * (1+2*Rlog h)^(j+2)) (𝓝[>] 0) (𝓝 0) := by
  have h := ((small (show 0 < half j / ((j+2:ℕ):ℝ) by unfold half; positivity)).pow
    (j+2)).const_mul C
  rw [zero_pow (by omega : j+2 ≠ 0),mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hp
  change 0 < x at hp
  rw [mul_pow,← Real.rpow_mul_natCast hp.le,div_mul_cancel₀ _ (by positivity),mul_assoc]

lemma twice (hh : 0 < h) (j : ℕ) : h^(j+1) = h^(half j) * h^(half j) := by
  rw [← Real.rpow_add hh,half,add_halves,← Nat.cast_succ,Real.rpow_natCast]

lemma restrict (j : ℕ) (hC : 0 < C) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z : ℝ, |z| ≤ 2*Rlog h →
      C*h^(j+1)*(1+|z|)^(j+2) ≤ (1/2:ℝ)^(j+1)*h^(half j) := by
  filter_upwards [self_mem_nhdsWithin,(suppression j C).eventually
    (ge_mem_nhds (by positivity : (0:ℝ) < (1/2:ℝ)^(j+1)))] with h hp hb z hz
  change 0 < h at hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (Real.rpow_pos_of_pos hp _).le)
  rw [twice hp j]
  have hh := pow_le_pow_left₀ (show 0 ≤ 1+|z| by positivity)
    (add_le_add_right hz 1) (j+2)
  refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
  exact le_of_eq (by ring)

end Corner.ShapeCut
