module
public import Resonant.PairDerivative.Center

@[expose] public noncomputable section
namespace Corner.PairWindow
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
open PhaseFiber PairDerivative
variable {D : PhaseFiber.Family 4 m n} {L : E n →L[ℝ] E n} {γ : E m → E n}

def size (z : Item) := 2*(z.axis+z.mixed)

structure Area (z : Item) (d : ℝ) : Prop where
  valid : z.Valid
  width : 0 < d
  small : d ≤ 1
  axis : d*4 < z.axis
  mixed : d*4 < z.mixed
  outer : size z+1 < z.r
  drift : PairDerivative.weight z*(size z+1)*d ≤ Real.sqrt d/2
  perturb : z.ε*(1+(size z+1)^2) ≤ Real.sqrt d/2
  residual : z.ε+z.ε*(1+(size z+1)^2)*(size z+1) < Real.sqrt d*d/8

lemma slow_size (h : PairRegime.Family R u) : Slow R (fun i => size (u i)) :=
  (Slow.const R 2).mul (h.axis.add h.mixed)

lemma shrink (hf : Slow R f) : ∀ᶠ i in R.l, f i * R.h i ≤ Real.sqrt (R.h i)/2 := by
  filter_upwards [R.pos,(hf.pow 2).small (show (0:ℝ)<1/4 by norm_num)] with i hp hs
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  apply Real.le_sqrt_of_sq_le
  linarith [mul_le_mul_of_nonneg_left hs.le hp.le]

lemma area (h : PairRegime.Family R u) : ∀ᶠ i in R.l, Area (u i) (R.h i) := by
  have hw := (slow_size h).add (Slow.const R 1)
  have hp := h.error.mul ((Slow.const R 1).add (hw.pow 2)).cost
  have hr := Isolate.small (h.error.add (hp.mul hw.cost)) 2
    (show (0:ℝ) < 1/8 by norm_num)
  have h₁ := (Slow.const R 4).lt h.axis_inv (h.valid.mono fun _ hi => hi.axis_pos)
  have h₂ := (Slow.const R 4).lt h.mixed_inv (h.valid.mono fun _ hi => hi.mixed_pos)
  filter_upwards [h.valid,R.scale,h.large hw,h₁,h₂,shrink ((PairDerivative.slow h).mul hw),
    slow_bound (show (0:ℝ) < 1/2 by norm_num) hp,hr]
    with i hi hs ho ha hm hd he hh
  have h₃ : R.h i ≤ Real.sqrt (R.h i) :=
    Real.le_sqrt_of_sq_le (by nlinarith [hs.1,hs.2])
  refine ⟨hi,hs.1,hs.2,ha,hm,ho,hd,(le_abs_self _).trans (he.le.trans (by linarith)),?_⟩
  rw [Real.rpow_two] at hh
  exact (Real.le_norm_self _).trans_lt (hh.trans_le (by
    linarith [mul_le_mul_of_nonneg_right h₃ hs.1.le]))

end Corner.PairWindow
