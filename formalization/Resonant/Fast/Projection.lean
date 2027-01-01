module
public import Resonant.Fast.Constant

@[expose] public noncomputable section
namespace Corner.Fast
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
open Zoom
variable {δ : ℝ}
variable (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
  (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
  (hL : 0 < p.L) (hγ : 0 < γ) (ch : Charts B p A₀ Ξ γ T₀ pwr)
  (hf : Freeze v p B.d D U A₀ γ p₀ Ξ)
include q hv hl hu hL hγ ch

lemma identity :
    ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∀ᶠ t in 𝓝 (0:ℝ),
      let w := move r u t
      let v := vectorAt B Ξ i w
      let v' := Drift.velocity B Ξ i w
      let e := profile B p i
      pair B v' (drive B p i) =
        (deriv (Ξ i w).b 0 - 2*(Ξ i w).b 0) * pair B v e +
        (Ξ i w).b 0 * pair B v' e - pair B v (product B (Drift.rate B.d V) p i) -
        pair B v' (product B (Z B.d V) p i) := by
  have hh := q.built.1
  filter_upwards [capture q hv hl hu hL hγ ch,Drift.open_slices ch hh] with i hi hs r u hr hu
  filter_upwards [hi r u hr hu,hs r u hr hu] with t hc ht
  have he := fixed_source (hh.1 i) hc.classical (realized hc.classical).1 ht.center hc.energy
  have h₁ := ht.frame.derivative (hh.1 i) he ht.vector ht.pot ht.eigen
  have h₂ := (ht.frame.test (hh.1 i) he).eq_of_nhds
  simp only [Drift.ratio_zero,one_smul,sub_self,zero_mul,add_zero,map_add] at h₁ h₂
  dsimp only [vectorAt,Drift.velocity]
  rw [← hc.speed,Drift.factor]
  linarith only [h₁,h₂]

include hf

theorem direct (hε : 0 < ε) :
    ∀ᶠ i in atTop, SquareBound (fun r => pair B (vectorAt B Ξ i r) (drive B p i) - d₀) ε := by
  filter_upwards [q.fast_response hv B.ok hl hu hL hγ hf hε,
    classical q hv hl hu hL hγ,ch.slices q.built.1] with i hi hc hs
  refine PulsePrep.box_germ hi ?_
  intro r u hr hu
  filter_upwards [hs r u hr hu] with t ht
  exact congrArg (· - d₀) (pair_rep ht.vec_real (realized hc).2)

theorem derivative_rate :
    Rate p.H (fun i r => pair B (Drift.velocity B Ξ i r) (drive B p i)) (-p.L-2) := by
  have hh := q.built.1
  have h₁ := unit_rate hh hf ch
  have h₂ := velocity_rate q hl hf ch
  have h₃ := profile_rate q hl
  have h₄ := Drift.eigen_rate hh hf 0
  have h₅ := of_limit (fun _ hε => Drift.speed_limit q hv hl hu hL hγ hf ch hε) p.H
  have h₆ := (Rate.fixed p.H (2:ℝ)).mul h₄ hh
  rw [zero_add] at h₆
  have h₇ := ((h₅.sub h₆).mul (inner h₁ h₃ hh) hh).lower hh
    (show -p.L-2 ≤ 0+(0+0) by linarith)
  have h₈ := (h₄.mul (inner h₂ h₃ hh) hh).lower hh
    (show -p.L-2 ≤ 0+(-p.L-1+0) by linarith)
  have h₉ := (inner h₁ (factor_rate q hl) hh).lower hh
    (show -p.L-2 ≤ 0+(-1) by linarith)
  have h₁₀ := (inner h₂ (potential_rate q hl) hh).lower hh
    (show -p.L-2 ≤ -p.L-1+(-1) by linarith)
  exact (((h₇.add h₈).sub h₉).sub h₁₀).congr (identity q hv hl hu hL hγ ch)


end Corner.Fast
