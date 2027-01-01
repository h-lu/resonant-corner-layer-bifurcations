module
public import Resonant.PairLocation.Size

@[expose] public noncomputable section
namespace Corner.PairLocation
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

lemma error (h : PairRegime.Family R u) : Slow R (fun i => (u i).ε) := by
  apply (Slow.const R 1).mono
  filter_upwards [h.error 0] with i hi
  simpa [Real.norm_eq_abs] using hi

lemma slow (h : PairRegime.Family R u)
    (hx : ∀ᶠ i in R.l, X i ∈ EndCriteria.roots (u i).W (u i).r) :
    Slow R (fun i => ‖X i‖) := by
  have hg := (reciprocal h).cost
  have he : Cost R false (fun i => (gap (u i)/8)⁻¹) := by
    simp only [inv_div]
    simpa only [div_eq_mul_inv] using (Cost.const R 8).mul hg
  have hp := small_lt h.error he (h.valid.mono fun _ hi => div_pos (gap_pos hi) (by norm_num))
  apply ((Slow.const R 1).add (((Slow.const R 8).mul
    (h.a.add ((Slow.const R 2).mul (error h)))).mul (reciprocal h))).mono
  filter_upwards [h.valid,hx,hp] with i hi hh hu
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (size hi ((le_abs_self _).trans hu.le) hh).trans (le_abs_self _)

lemma residual (h : PairRegime.Family R u)
    (hx : ∀ᶠ i in R.l, X i ∈ EndCriteria.roots (u i).W (u i).r) :
    Cost R true (fun i => (u i).model (X i)) := by
  have hs := slow h hx
  have he := h.error.add ((h.error.mul ((Slow.const R 1).add (hs.pow 2)).cost).mul hs.cost)
  apply Cost.of_le he
  filter_upwards [h.valid,hx] with i hi hh
  have hv := hi.data.value hh.1
  rw [(NearZero.eq_zero hi.data _).mp hh.2,zero_sub,norm_neg] at hv
  exact hv.trans (Real.le_norm_self _)

def fst (z : Item) (x : E 4) := ‖z.D.fst x‖
def snd (z : Item) (x : E 4) := ‖z.D.snd x‖
def eqn (z : Item) (x y : ℝ) := 2*z.speed + (z.B*x^2 + z.C*y^2)

lemma first (z : Item) (x : E 4) :
    ‖eqn z (fst z x) (snd z x) * fst z x‖ ≤ 2 * ‖z.model x‖ := by
  have ht := z.D.bound₁ (z.model x)
  unfold Item.model DilateField.base Item.field PairCubic.field at ht
  rw [map_add,map_smul,PairAxes.Axes.left,← add_smul,norm_smul,Real.norm_eq_abs] at ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ fst z x from norm_nonneg _),
    show eqn z (fst z x) (snd z x) =
      2*(z.speed+PairCubic.amp z.B z.C (z.D.fst x) (z.D.snd x)) by
        unfold eqn fst snd PairCubic.amp; ring,abs_mul,abs_of_pos two_pos,mul_assoc]
  exact mul_le_mul_of_nonneg_left ht two_pos.le
lemma second (z : Item) (x : E 4) :
    ‖eqn z (snd z x) (fst z x) * snd z x‖ ≤ 2 * ‖z.model x‖ := by
  have ht := z.D.bound₂ (z.model x)
  unfold Item.model DilateField.base Item.field PairCubic.field at ht
  rw [map_add,map_smul,PairAxes.Axes.right,← add_smul,norm_smul,Real.norm_eq_abs] at ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ snd z x from norm_nonneg _),
    show eqn z (snd z x) (fst z x) =
      2*(z.speed+PairCubic.amp z.B z.C (z.D.snd x) (z.D.fst x)) by
        unfold eqn snd fst PairCubic.amp; ring,abs_mul,abs_of_pos two_pos,mul_assoc]
  exact mul_le_mul_of_nonneg_left ht two_pos.le

end Corner.PairLocation
