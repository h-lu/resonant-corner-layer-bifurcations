module
public import Resonant.Minimum.Second

@[expose] public noncomputable section
namespace Corner.Minimum
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}
variable {κ θ β : ℝ} {σ : ℕ → ℝ}
open Slope
variable {g₁ y₁ c₁ G₁ : ℕ → Controls → Line} {hh : Down p.H}

lemma divide_main (m x M S ν z : ℝ) (h₁ : M ≠ 0) (h₂ : ν ≠ 0) (h₃ : S ≠ 0)
    (hx : z = ν / S) :
    m/(S*M) - x/S = (m - ν*(M*(ν⁻¹*x)))/ν * (z*M⁻¹) := by
  rw [hx]
  field_simp

lemma normalized_value (ch : Charts B p A₀ Ξ γ T₀ pwr)
    (he : Estimates hh Ξ (direct B p A₀ Ξ) y₁ c₁) :
    Control.Rapid p.H (fun i r => (Ξ i r).m 0 / (p.S i * (Ξ i r).M₃ B.d 0) -
      PulsePrep.projected p B.d A₀ Ξ i r / p.S i) := by
  have hm := (inv_mass_track ch hh).start
  refine (he.value.left (((Rate.power hh (-p.D₀)).poly).mul hm hh) hh).congr ?_
  filter_upwards [ch.slices hh] with i hi r u hr hu
  filter_upwards [hi r u hr hu] with a ha
  have hr₀ := ha.err_real
  rw [time_zero] at hr₀
  have hp := pair_rep ha.vec_real hr₀
  have heq : massD B (Ξ i (move r u a)).toRealChart 0 =
      (Ξ i (move r u a)).M₃ B.d 0 := ha.mass_eq
  have h₁ := ha.positive.ne'
  have h₂ := (Slope.positive hh i).ne'
  have h₃ := (PulsePrep.positive_S hh i).ne'
  simp only [PulsePrep.projected,direct,vector,force,Slope.source,mass,map_smul,
    smul_eq_mul,hp,heq]
  rw [heq] at h₁
  have hx : p.H i ^ (-p.D₀) = p.nu i / p.S i := by
    rw [Pulses.nu,mul_div_cancel_left₀ _ h₃]
  exact divide_main _ _ _ _ _ _ h₁ h₂ h₃ hx

lemma slope_identity (ch : Charts B p A₀ Ξ γ T₀ pwr) (hh : Down p.H)
    (ht : Track hh (force B p A₀)) :
    ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∀ᶠ a in 𝓝 (0:ℝ),
      let w := move r u a
      deriv (direct B p A₀ Ξ i w) 0 + deriv (Ξ i w).b 0 * projection B p A₀ Ξ i w 0 =
        coefficient B p A₀ Ξ i w (Slope.source B p A₀ i w 0)
          (deriv (Slope.source B p A₀ i w) 0) / p.nu i := by
  filter_upwards [(mass_track ch hh).regular,(vector_track ch hh).regular,ht.regular]
    with i hi hj hk r u hr hu
  filter_upwards [hi r u hr hu,hj r u hr hu,hk r u hr hu] with a hm hv he
  have dm := (hm.differentiableAt (by simp)).hasDerivAt
  have dv := (hv.differentiableAt (by simp)).hasDerivAt
  have de := (he.differentiableAt (by simp)).hasDerivAt
  have hd := dm.mul (((pair B).hasFDerivAt.comp_hasDerivAt _ dv).clm_apply de)
  dsimp only
  refine (congrArg (· + deriv (Ξ i (move r u a)).b 0 * projection B p A₀ Ξ i (move r u a) 0) hd.deriv).trans ?_
  have hd' : deriv (force B p A₀ i (move r u a)) 0 =
      (p.nu i)⁻¹ • deriv (Slope.source B p A₀ i (move r u a)) 0 :=
    deriv_fun_const_smul_field (p.nu i)⁻¹ (Slope.source B p A₀ i (move r u a))
  rw [div_eq_inv_mul,← Slope.smul,hd']
  rfl

end Corner.Minimum
