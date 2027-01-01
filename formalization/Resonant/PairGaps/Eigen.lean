module
public import Resonant.DiagonalPair.Robust

@[expose] public noncomputable section
namespace Corner.PairGaps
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
open PairWindow DiagonalPair

def radial (z : Item) := 2*z.a
def transverse (z : Item) := ((z.C-z.B)/2)*z.axis^2
def plus (z : Item) := (z.B+z.C)*z.mixed^2
def minus (z : Item) := (z.B-z.C)*z.mixed^2

structure Gaps (z : Item) (d : ℝ)  : Prop extends Area z d where
  axial : 2*Real.sqrt d ≤ |radial z|
  lateral : 2*Real.sqrt d ≤ |transverse z|
  same : 2*Real.sqrt d ≤ |plus z|
  opposite : 2*Real.sqrt d ≤ |minus z|

lemma large (hi : Slow R (fun i => (f i)⁻¹)) (hn : ∀ᶠ i in R.l, f i ≠ 0) :
    ∀ᶠ i in R.l, 2*Real.sqrt (R.h i) ≤ |f i| := by
  filter_upwards [(hi.pow 2).small (show (0:ℝ) < 1/4 by norm_num),hn,R.pos] with i ha he hp
  rw [inv_pow,← div_eq_mul_inv,div_lt_iff₀ (sq_pos_of_ne_zero he)] at ha
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [mul_pow,Real.sq_sqrt hp.le,sq_abs]
  linarith

end Corner.PairGaps
