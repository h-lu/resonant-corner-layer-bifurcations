module
public import Resonant.Minimum.Curves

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

lemma inverse_power (hh : Down H) (κ : ℝ) (n : ℕ) :
    Poly H (fun i _ => ((H i^κ)^n)⁻¹) := by
  refine ((Rate.power hh (-κ)).poly.pow hh n).congr ?_
  refine Eventually.of_forall fun i _ _ _ _ => Eventually.of_forall fun _ => ?_
  rw [Real.rpow_neg (hh.1 i).le,inv_pow]

lemma block_poly (hh : Down p.H) (ch : Charts B p A₀ Ξ γ T₀ pwr)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (he : Track hh (force B p A₀)) (κ : ℝ) :
    Poly p.H (fun i r => (p.nu i)⁻¹ • block B p A₀ Ξ κ i r 0) := by
  have h₀ := (inv_mass_track ch hh).start
  have h₁ := (inv_height_track ch hh κ).start
  have h₂ := (ch.inverse hh).app he.start hh
  have h₃ := (ch.vector hh).bilin he.start hh (pair B)
  have h₄ := (eigen_small hh hf).poly
  have h₅ := h₂.smul (((Rate.fixed p.H (-1:ℝ)).poly).mul (inverse_power hh κ 7) hh) hh
  have h₆ := h₃.mul ((inverse_power hh κ 10).mul h₀ hh) hh
  refine ((h₅.prod h₆ hh).prod (h₄.mul h₁ hh) hh).congr ?_
  refine Eventually.of_forall fun i r u _ _ => Eventually.of_forall fun t => ?_
  simp only [block,param,parD,ScalarModel.scaled,ScalarModel.forcing,Prod.smul_mk,
    force,Slope.source,reducedAt,vectorAt,mass,height,spanD,smul_eq_mul,map_smul,
    smul_smul,div_eq_mul_inv,mul_inv_rev,neg_one_mul]
  rw [Prod.mk.injEq,Prod.mk.injEq]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [mul_comm (p.nu i)⁻¹]
  · ring
  · ring

def stretchArg (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (κ : ℝ) (σ : ℕ → ℝ) (i : ℕ) (r : Controls) (t : ℝ) :=
  Dilation.dilate (param B p A₀ Ξ κ i r t) (σ i)

def CoreOrigin (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (κ : ℝ) (hh : Down p.H) :=
  Origin hh (fun i r => (param B p A₀ Ξ κ i r 0).1.1)

lemma argument (hh : Down p.H) (ch : Charts B p A₀ Ξ γ T₀ pwr)
    (ho : CoreOrigin B p A₀ Ξ κ hh) (hs : Stretch p σ)
    (hb : Vanishing (fun i r => (σ i)⁻¹ • block B p A₀ Ξ κ i r 0)) :
    Origin hh (fun i r => stretchArg B p A₀ Ξ κ σ i r 0) ∧
    Track hh (fun i r t => stretchArg B p A₀ Ξ κ σ i r (σ i*t)) := by
  have hp : Rate p.H (fun i r => (σ i)⁻¹ • block B p A₀ Ξ κ i r 0) 0 :=
    ⟨1,one_pos,(hb _ one_pos).mono fun i hi => by simpa only [Real.rpow_zero,mul_one]⟩
  have ht := (block_track ch hh κ).divide_clock hs.small.poly (fun i => (hs.pos i).ne') hp.poly
  have ht₁ := ht.clm (ContinuousLinearMap.fst ℝ (X B × ℝ) ℝ)
  have ht₂ := ht.clm (ContinuousLinearMap.snd ℝ (X B × ℝ) ℝ)
  have hz := hb.origin hh
  have hz₁ : Origin hh (fun i r => ((σ i)⁻¹ • block B p A₀ Ξ κ i r 0).1) :=
    (continuous_fst.tendsto _).comp hz
  have hz₂ : Origin hh (fun i r => ((σ i)⁻¹ • block B p A₀ Ξ κ i r 0).2) :=
    (continuous_snd.tendsto _).comp hz
  exact ⟨(((Origin.prod ho hz₁).prod hz₂).prod ((hs.small.vanish hh).origin hh)),
    ((((core_track ch hh κ).clock hs.small.poly).prod ht₁).prod ht₂).prod
      (Track.fixed hs.small.poly hh)⟩


end Corner.Minimum
