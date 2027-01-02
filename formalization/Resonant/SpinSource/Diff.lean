module
public import Resonant.SpinSource.Mix

@[expose] public noncomputable section
namespace Corner.SpinSource
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
open Strip (Plane)
open Away (Regime)
open SpinZero (Hit)
open SpinCenter (Anchor across inside band)
open SpinMoment (lag)
open ShapeStrip (Block)
open SlowSource (rhs partner)
open PoleSource (Pair Sources formula at_zero profile_bound gate_bound gate_off envelope controlled
  restore unit_of_frame)
open ShapeFrame (waves)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ ρ A B r : ℝ} {n m j : ℕ} {σ τ : Bool} {α β : ℂ}
  {ι : Type} {R : Regime ι} {N D : ι → ℕ} {W : ι → ℝ}
  {P : Revolution} {G : Block v P} {x y z s : ℝ} {f g u w : Wave}

open Carrier (mult factors product_norm)
open PoleSource (partner_rapid source_formula)
variable {M' : Cylinder}

lemma bound (τ : Bool) (hd : Strip.Valid M h) (hu : Bounded u)
    (hm : ∀ z x, ‖multiplier M h z x‖ ≤ A) (hf : ∀ z x, ‖u z x‖ ≤ B) :
    rapidWave (rhs τ M h u) ∧ waveNorm (rhs τ M h u) ≤ A*B*2 := by
  have ha : 0 ≤ A := (norm_nonneg _).trans (hm 0 0)
  have hb : 0 ≤ B := (norm_nonneg _).trans (hf 0 0)
  have hi : rapidWave (mult M h u) := hd.mult_rapid hu.rapid
  have hj := partner_rapid τ hu.rapid
  rw [source_formula]
  refine ⟨mul_rapid hi hj,(product_norm (c := A*B) hi hj ?_).trans
    (mul_le_mul_of_nonneg_left (hu.partner_le τ) (by positivity))⟩
  intro z x
  exact factors (by rw [Complex.norm_real]; exact hm z x) (hf z x)

lemma source_diff (τ : Bool) (hd : Strip.Valid M h) (hd' : Strip.Valid M' t)
    (hu : Bounded u) (hw : Bounded w)
    (hm : ∀ z x, Pair (multiplier M h z x) (multiplier M' t z x) δ A)
    (hf : ∀ z x, Pair (u z x) (w z x) δ B) :
    waveNorm (rhs τ M' t w - rhs τ M h u) ≤ (6*A*B)*|δ| := by
  have ha : 0 ≤ A := (norm_nonneg _).trans (hm 0 0).left
  have hb : 0 ≤ B := (norm_nonneg _).trans (hf 0 0).left
  let p := mult M' t w - mult M h u
  let q := mult M' t (partner τ w - partner τ u)
  have hp : rapidWave p := sub_rapid (hd'.mult_rapid hw.rapid) (hd.mult_rapid hu.rapid)
  have hq : rapidWave q := hd'.mult_rapid
    (sub_rapid (partner_rapid τ hw.rapid) (partner_rapid τ hu.rapid))
  have he : rhs τ M' t w - rhs τ M h u = p * partner τ u + q * w := by
    rw [source_formula,source_formula]
    funext z x
    simp only [p,q,mult,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
    ring
  have h₁ (z x : ℝ) : ‖p z x‖ ≤ (A*|δ|)*B+A*(B*|δ|) := by
    have h : p z x = ((multiplier M' t z x-multiplier M h z x : ℝ):ℂ)*w z x +
        (multiplier M h z x : ℂ)*(w z x-u z x) := by
      simp only [p,mult,Pi.sub_apply,Complex.ofReal_sub]; ring
    rw [h]
    exact (norm_add_le ..).trans (add_le_add
      (factors (by rw [Complex.norm_real]; exact (hm z x).diff) (hf z x).right)
      (factors (by rw [Complex.norm_real]; exact (hm z x).left) (hf z x).diff))
  have h₂ (z x : ℝ) : ‖q z x‖ ≤ A*(B*|δ|) := by
    apply factors (by rw [Complex.norm_real]; exact (hm z x).right)
    cases τ
    · simpa only [partner,Bool.false_eq_true,↓reduceIte,Pi.sub_apply,Pi.star_apply,
        ← star_sub,norm_star] using (hf z x).diff
    exact (hf z x).diff
  rw [he]
  have hk := partner_rapid τ hu.rapid
  refine (Trial.wave_add (mul_rapid hp hk) (mul_rapid hq hw.rapid)).trans
    ((add_le_add (product_norm hp hk h₁) (product_norm hq hw.rapid h₂)).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left (hu.partner_le τ) (by positivity))
    (mul_le_mul_of_nonneg_left hw.norm (by positivity))).trans ?_
  exact le_of_eq (by ring)

end Corner.SpinSource
