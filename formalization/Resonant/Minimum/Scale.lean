module
public import Resonant.Minimum.Forcing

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

lemma nu_small (hh : Down p.H) : Control.Rapid p.H (fun i _ => p.nu i) := by
  intro b
  obtain ⟨n,hn⟩ := exists_nat_gt b
  refine Rate.const one_pos ?_
  filter_upwards [eventually_ge_atTop n,hh.2.2.eventually (gt_mem_nhds zero_lt_one)] with i hi he
  rw [Real.norm_of_nonneg (Slope.positive hh i).le,one_mul,Annulus.nu_eq p (hh.1 i),← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_ge (hh.1 i) (le_of_lt he)
  exact hn.le.trans (by exact_mod_cast (show n ≤ p.J+i+N by omega))

lemma eigen_small (hh : Down p.H) (hf : Freeze v p d D U A₀ γ p₀ Ξ) :
    Control.Rapid p.H (fun i r => (p.nu i)⁻¹ * (Ξ i r).b 0) := by
  obtain ⟨C,_,hb⟩ := hf.2.2.1
  intro b
  refine ⟨1,one_pos,?_⟩
  filter_upwards [hb,PulsePrep.absorb hh C (-p.D₀+b)] with i hi he
  have hp := Slope.positive hh i
  have hn := PulsePrep.scale_box hi.1 (p.nu i)⁻¹
  rw [Real.rpow_add (hh.1 i),← mul_assoc,← Pulses.nu] at he
  rw [abs_of_pos (inv_pos.mpr hp)] at hn
  rw [one_mul]
  exact (Bound.real.mpr hn).mono ((mul_le_mul_of_nonneg_left he (inv_pos.mpr hp).le).trans_eq
      (inv_mul_cancel_left₀ hp.ne' _))

structure Stretch (p : Pulses N) (σ : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < σ i
  small : Control.Rapid p.H (fun i _ => σ i)
  ratio : Poly p.H (fun i _ => σ i / p.nu i)

lemma stretch {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℕ → Controls → Y} (hh : Down p.H)
    (hp : Poly p.H (fun i r => (p.nu i)⁻¹ • F i r)) :
    ∃ σ, Stretch p σ ∧ Vanishing (fun i r => (σ i)⁻¹ • F i r) := by
  obtain ⟨b,hb⟩ := hp
  let c := 1-b
  let σ := fun i => p.H i ^ (-c) * p.nu i
  have h₀ := (Rate.power hh (-c)).poly
  refine ⟨σ,⟨fun i => mul_pos (Real.rpow_pos_of_pos (hh.1 i) _) (Slope.positive hh i),
    (nu_small hh).mul h₀ hh, h₀.congr ?_⟩,?_⟩
  · refine Eventually.of_forall fun i _ _ _ _ => Eventually.of_forall fun _ => ?_
    exact mul_div_cancel_right₀ _ (Slope.positive hh i).ne'
  · refine ((hb.smul (Rate.power hh c) hh).vanish hh (by unfold c; linarith)).congr ?_
    refine Eventually.of_forall fun i _ _ _ _ => Eventually.of_forall fun _ => ?_
    unfold σ
    rw [Real.rpow_neg (hh.1 i).le,mul_inv,inv_inv,smul_smul]


end Corner.Minimum
