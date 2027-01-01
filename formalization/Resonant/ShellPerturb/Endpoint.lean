module
public import Resonant.ShellPerturb.Spectrum

@[expose] public noncomputable section
namespace Corner.ShellPerturb
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}
open Shell ShellInvariant ShellLevels RadialGround SeedEstimate
variable {χ η f g : Line} {I : ℝ} {D : Built v (0 : Field N) R} {H : Built v (seed N k I χ) U}
  {hd : Geometry ((shell N).mean p)} {hN : 2 ≤ N}
open Angular Harmonic ShellRadial
variable {S : System N h (R h) f δ} {Y W : Field N}
variable {γ ρ τ ξ β : ℝ}

variable {L K : ℝ} {τ₀ : ℕ → ℝ → ℝ} {H₀ : ℕ → ℝ}


def endpt (a K : ℝ) (N l : ℕ) := Real.sqrt a / Real.sqrt (eigen N l+K)

lemma endpt_mul (ha : 0 < a) (hb : 0 < eigen N l + K) :
    endpt a K N l ^ 2 * (eigen N l+K) = a := by
  rw [endpt,div_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le,div_mul_cancel₀ _ hb.ne']

lemma growth (hN : 2 ≤ N) (K : ℝ) :
    Tendsto (fun l : ℕ => eigen N l+K) atTop atTop := by
  refine tendsto_atTop_add_const_right _ _ ?_
  apply tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop N] with l hl
  have ht : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  exact le_trans (by nlinarith : (l:ℝ) ≤ (l:ℝ)^2) (eigen_bounds hN hl).1

lemma endpt_down (hN : 2 ≤ N) (ha : 0 < a) (K : ℝ) :
    Tendsto (endpt a K N) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have ht := (Real.tendsto_sqrt_atTop.comp (growth hN K)).inv_tendsto_atTop
    unfold endpt
    simpa [endpt,Function.comp_def,div_eq_mul_inv] using ht.const_mul (Real.sqrt a)
  filter_upwards [(growth hN K).eventually (eventually_gt_atTop 0)] with l hl
  exact div_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hl)

lemma lower_upper (a : ℝ) (hK : 0 < K) (he : 0 < eigen N l + -K) :
    endpt a K N l ≤ endpt a (-K) N l :=
  div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr he)
    (Real.sqrt_le_sqrt (by linarith))

lemma consecutive (hN : 2 ≤ N) (ha : 0 < a) (K : ℝ) :
    ∀ᶠ l in atTop, endpt a (-K) N (l+1) < endpt a K N l := by
  filter_upwards [(growth hN K).eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop K)] with l hl hk
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  refine div_lt_div_of_pos_left (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hl)
    (Real.sqrt_lt_sqrt hl.le ?_)
  simp only [eigen,Nat.cast_add,Nat.cast_one]
  linarith


end Corner.ShellPerturb
