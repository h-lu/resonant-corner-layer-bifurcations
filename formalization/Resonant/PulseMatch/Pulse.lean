module
public import Resonant.PulseMatch.Weight
public import Resonant.PulseInput.Flat

@[expose] public noncomputable section
namespace Corner.PulseMatch
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z₁ X₁ : ℝ → X B} {G₁ : ℝ → Field N}
open PulseLine
variable {τ : ι → ℝ} {e z₀ : ι → X B} {f₀ : ι → RealPath N}
  {δ : ι → ℝ} {u₁ : ι → Controls}
open Mixed
variable {R₀ : Regime ι} {P₁ P₂ : ι → ℝ → X B} {Λ : ι → Line}
variable {hh : Down p.H}
open PulseCoeff Up
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
variable {R₁ : Refs N} {W₁ : Jets N} {χ₁ χ₂ : Line} {b₀ : ℝ} {S : Set (Data N)}
  {r₂ : Controls} {M : Coeff N} {h₀ : ℝ}

open Control
variable (c₀ : Setting v B.d p R₁ W₁)


open PulseInput
lemma point_bound {F : Controls → X B} (hb : Bound F a) (y : ↥B.d.closed) :
    Bound (fun r => F r y) a := by
  intro r hr
  refine ⟨((F r).norm_coe_le_norm _).trans (hb _ hr).1,fun u hu => ?_⟩
  obtain ⟨v,hv,he⟩ := (hb _ hr).2 u hu
  exact ⟨v y,(ContinuousMap.evalCLM ℝ y : X B →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hv,
    (v.norm_coe_le_norm _).trans he⟩

lemma grid_power (hh : Down H) (hc : 0 < c) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ h ∈ grid H i, c*(H i)^((n:ℝ)+1) ≤ h^n := by
  filter_upwards [grid_soon hh (on_power hc n)] with i hi h hb
  exact hi h hb _ ⟨by linarith [hb.2],by linarith [hb.1]⟩

include q₀

lemma point_eq (hb : h ∈ grid p.H i) (hr : Box r₀) (hu : Box r₁)
    (t : ℝ) (x : ↥B.d.closed) :
    let r := move r₀ r₁ t
    Corner.residual (p.dataAt B.d r) (Corner.adjusted p B.d A₀ i r) h x =
      PulsePrep.err p B.d A₀ i 0 h r x + h/p.H i * mainTerm B p i r x := by
  obtain ⟨_,_,hg⟩ := q₀.built.2.2
  obtain ⟨he,hf⟩ := hg.reg i
  have hr₁ : ContinuousOn (Fast.source p i) B.d.closed :=
    (continuous_const.mul (Annulus.lap_reg he.1).continuous).continuousOn
  have hr₂ : ContinuousOn (slowSource p i) B.d.closed :=
    (continuous_const.mul (Annulus.lap_reg hf.1).continuous).continuousOn
  have hm := q₀.split hb hr hu t x.property 0
  simp only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one] at hm
  dsimp only [mainTerm,Slope.trial,Fast.drive,Slope.slow,ContinuousMap.smul_apply,
    ContinuousMap.sub_apply,smul_eq_mul]
  rw [← restrict_real (B := B) hr₁ x,← restrict_real (B := B) hr₂ x,hm,
    ← Slope.ratio q₀.built.1 i]
  simp only [Fast.source,PulsePrep.fast,slowSource,Pi.smul_apply,smul_eq_mul]
  ring

lemma adjusted_small (hv : Calibrated v) (hu : Reference v B.d D U) (hγ : 0 < γ) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ h ∈ grid p.H i, ∀ x ∈ B.d.closed,
      Bound (fun r => Corner.residual (p.dataAt B.d r) (Corner.adjusted p B.d A₀ i r) h x)
        (h^n) := by
  have hh := q₀.built.1
  obtain ⟨C,hC,hb⟩ := pulse_size q₀ hv hu hγ ((n:ℝ)+1)
  obtain ⟨L,hL,he⟩ := q₀.err_jet B.ok 0 0
  filter_upwards [hb,he,PulsePrep.flat_mass hh ((n:ℝ)+1),
    grid_power hh (by positivity : 0 < L+2*C) n] with i hm hr hj hs h ht x hx
  have h₁ := from_jet (hr _ ht) hx
  have h₂ := scale (point_bound hm ⟨x,hx⟩) (h / p.H i)
  apply ((h₁.add h₂).mono _).congr
  · exact fun _ _ hr hu => .of_forall fun t => point_eq q₀ ht hr hu t ⟨x,hx⟩
  refine le_trans ?_ (hs h ht)
  have h₃ : |h/p.H i| ≤ 2 := by
    rw [abs_of_pos (div_pos (grid_pos hh ht) (hh.1 i))]
    exact (div_le_iff₀ (hh.1 i)).mpr ht.2
  rw [add_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hj hL.le)
    (mul_le_mul_of_nonneg_right h₃ (mul_nonneg hC.le (Real.rpow_nonneg (hh.1 i).le _)))


end Corner.PulseMatch
