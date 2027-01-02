module
public import Resonant.FlatForm.Coercive

@[expose] public noncomputable section
namespace Corner.FlatForm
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
open Strip Trial
variable {F G : Strip.Field} {I J₀ : Axis} {p₀ : Plane}


lemma scalar (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 0 < a) (hc : 9*c ≤ a/2)
    (he : a*z^2 ≤ x*y + 9*c*z*z + b*x^2) :
    z ≤ Real.sqrt ((1+|b|)/(a/2)) * (x+y) := by
  have ha : 0 < a/2 := by positivity
  have hh : 0 ≤ (1+|b|)/(a/2) := by positivity
  have hb : (a/2)*z^2 ≤ (1+|b|)*(x+y)^2 := by
    have hs : x^2 ≤ (x+y)^2 := by gcongr; exact le_add_of_nonneg_right hy
    nlinarith only [he,mul_le_mul_of_nonneg_right hc (sq_nonneg z),
      mul_le_mul (le_abs_self b) hs (sq_nonneg x) (abs_nonneg _),sq_nonneg x,sq_nonneg y,
      mul_nonneg hx hy]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hh,div_mul_eq_mul_div,le_div_iff₀' ha]
  exact hb

def constant (S : Scale) (M : Cylinder) := Real.sqrt ((1+|S.d|)/(coercivity M/2))

lemma Control.stable (hm : ModelSmooth M) (hd : Valid M h) (hs : S.L.potential = v.lower)
    (hc : Control S M h c) (he : 9*c ≤ coercivity M/2) : Trial.Stable v M h (constant S M) := by
  have hp := coercivity_pos hm
  refine ⟨by unfold constant; positivity,?_⟩
  intro f u hf hu
  apply scalar (wave_nonneg _) (wave_nonneg _) hp he
  refine (core_bound S M h hu.1).trans (add_le_add ?_ le_rfl)
  have ht := hc.bound hd hs hu.1 hu.1
  rw [norm_sub_rev,hu.2 _ hu.1] at ht
  have hr := (Complex.re_le_norm _).trans ht
  rw [Complex.sub_re] at hr
  linarith only [hr,(Complex.re_le_norm _).trans (norm_bound hu.1 hf)]

def Small (S : Scale) (M : Cylinder) :=
  ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Control S M h (C * rate h)

theorem Small.stable (hm : ModelSmooth M) (hs : S.L.potential = v.lower) (hf : Small S M) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Trial.Stable v M h (constant S M) := by
  obtain ⟨C,_,hc⟩ := hf
  have ht := (Trial.small.const_mul C).const_mul 9
  rw [mul_zero,mul_zero] at ht
  filter_upwards [valid hm,hc,ht.eventually (ge_mem_nhds (half_pos (coercivity_pos hm)))]
    with h hd hu he
  exact hu.stable hm hd hs he


end Corner.FlatForm
