module
public import Resonant.Trial.Energy

@[expose] public noncomputable section
namespace Corner.Trial
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}


def width (h : ℝ) := 1 + 2*Rlog h
def rate (h : ℝ) := h * width h ^ 2

lemma one_width (h : ℝ) : 1 ≤ width h :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))

lemma le_rate (hh : 0 ≤ h) : h ≤ rate h :=
  le_mul_of_one_le_right hh (one_le_pow₀ (one_width _))

lemma rate_pos (hh : 0 < h) : 0 < rate h := hh.trans_le (le_rate hh.le)

lemma widths (n : ℕ) : Tendsto (fun h => h * width h ^ n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hzero : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds <| tendsto_id
  by_cases hn : n = 0
  · simpa [hn] using hzero
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have hr : 0 < (1:ℝ)/(2*n) := by positivity
  have ht := (tendsto_log_mul_rpow_nhdsGT_zero hr).pow 2
  have hs := hzero.rpow_const (Or.inr hr.le)
  rw [Real.zero_rpow hr.ne'] at hs
  have he := ((hs.pow 2).add (ht.const_mul 2)).pow n
  simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,zero_pow hn] using
    (he.congr' (show (fun h : ℝ => ((h ^ ((1:ℝ)/(2*n)))^2 +
      2 * (Real.log h * h ^ ((1:ℝ)/(2*n)))^2)^n) =ᶠ[𝓝[>] 0] fun h => h*width h^n from by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hx : 0 < t := ht
      have ha : ((t ^ ((1:ℝ)/(2*n)))^2)^n = t := by
        rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hx.le]
        push_cast
        rw [show (1:ℝ)/(2*n)*2*n = 1 by field_simp,Real.rpow_one]
      rw [width,Rlog,one_div t,Real.log_inv,neg_sq,mul_pow,
        show ∀ a b : ℝ, a + 2*(b*a) = a*(1+2*b) by intros; ring,mul_pow,ha]))

lemma small : Tendsto rate (𝓝[>] (0:ℝ)) (𝓝 0) := widths 2



lemma small_error (R B D C : ℝ) :
    Tendsto (fun h => error R B (D*h) (C*rate h) + C*rate h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := widths 4
  have hz : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hs := small.const_mul C
  have he := (((ht.const_mul (R^2 * C^2 / D)).add
    (hs.mul (((hs.const_mul R).add_const B |>.add_const B).const_mul R))).add
    ((((hz.const_mul D).mul_const B).add (hs.mul_const (R*2))).const_mul (2*B))).add hs
  simp only [mul_zero,zero_mul,zero_add,add_zero] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hx : 0 < t := ht
  dsimp [error,rate]
  rw [one_div, mul_inv]
  field_simp
  ring


end Corner.Trial
