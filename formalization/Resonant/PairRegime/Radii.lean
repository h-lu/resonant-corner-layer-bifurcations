module
public import Resonant.PairRegime.Item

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

namespace Item.Valid
variable (h : z.Valid)
include h

lemma axis_pos : 0 < z.axis := Real.sqrt_pos.mpr (div_pos (mul_pos two_pos h.pos) h.first)
lemma mixed_pos : 0 < z.mixed :=
  Real.sqrt_pos.mpr (div_pos (mul_pos two_pos h.pos) (abs_pos.mpr h.plus))

lemma axis_sq : z.B * z.axis^2 = 2*z.a := by
  rw [Item.axis,Real.sq_sqrt (div_pos (mul_pos two_pos h.pos) h.first).le,
    mul_div_cancel₀ _ h.first.ne']

lemma mixed_sq : |z.B+z.C| * z.mixed^2 = 2*z.a := by
  rw [Item.mixed,Real.sq_sqrt (div_pos (mul_pos two_pos h.pos) (abs_pos.mpr h.plus)).le,
    mul_div_cancel₀ _ (abs_pos.mpr h.plus).ne']

lemma speed_abs : |z.speed| = z.a := NearZero.sign_abs h.pos z.t

end Item.Valid

namespace Family
variable (h : Family R u)
include h

lemma axis : Slow R (fun i => (u i).axis) :=
  ((Slow.const R 2 |>.mul h.a).div h.Bi).sqrt

lemma mixed : Slow R (fun i => (u i).mixed) := by
  have hi : Slow R (fun i => |(u i).B+(u i).C|⁻¹) := by
    simpa only [abs_inv] using h.plus.abs
  exact ((Slow.const R 2 |>.mul h.a).div hi).sqrt

lemma axis_inv : Slow R (fun i => (u i).axis⁻¹) := by
  unfold Item.axis
  simp only [← Real.sqrt_inv,div_eq_mul_inv,mul_inv,inv_inv]
  exact (((Slow.const R _).mul h.ai).mul h.B).sqrt

lemma mixed_inv : Slow R (fun i => (u i).mixed⁻¹) := by
  unfold Item.mixed
  simp only [← Real.sqrt_inv,div_eq_mul_inv,mul_inv,inv_inv]
  exact (((Slow.const R _).mul h.ai).mul (h.B.add h.C).abs).sqrt

lemma large (hf : Slow R f) : ∀ᶠ i in R.l, f i < (u i).r := by
  have he := flat_zero (h.radius.mul hf.cost)
  filter_upwards [h.valid,he.eventually (gt_mem_nhds zero_lt_one)] with i hi hj
  rwa [← div_lt_one hi.radius,div_eq_inv_mul]

end Family

end Corner.PairRegime
