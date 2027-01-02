module
public import Resonant.Fast.Resolvent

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

lemma inverse_identity :
    ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∀ᶠ t in 𝓝 (0:ℝ),
      let w := move r u t
      image B p A₀ Ξ (drive B p) i w =
        remove (vectorAt B Ξ i w) (profile B p i) - image B p A₀ Ξ (product B (Z B.d V) p) i w := by
  filter_upwards [capture q hv hl hu hL hγ ch,Drift.open_slices ch q.built.1]
    with i hi hs r u hr hu
  filter_upwards [hi r u hr hu,hs r u hr hu] with t hc ht
  have he := invert_field (line_at ht.slice) hc.classical (realized hc.classical).1
    ht.center hc.energy
  rw [map_add] at he
  simp only [image,reduced]
  exact eq_sub_of_add_eq he

include hf

lemma inverse_rate :
    Rate p.H (fun i r => emb B (image B p A₀ Ξ (drive B p) i r)) (-1-p.L) := by
  have hh := q.built.1
  have h₀ := local_product q hv hl hu hL hγ
  have h₁ := ((inverse_flat q hv hl hL hf ch h₀).map (emb B)).rate
    (image_size hh ch (potential_rate q hl))
  have h₂ := unit_rate hh hf ch
  have h₃ := profile_rate q hl
  have h₄ := h₂.smul (inner h₂ h₃ hh) hh
  rw [add_zero,add_zero] at h₄
  refine (((h₃.sub h₄).lower hh (by linarith : -1-p.L ≤ 0)).sub h₁).congr ?_
  filter_upwards [inverse_identity q hv hl hu hL hγ ch] with i hi r u hr hu
  filter_upwards [hi r u hr hu] with t ht
  dsimp only at ht
  rw [ht,remove_apply,map_sub,map_sub,map_smul]

def weightedResponse (B : Base N) (p : Pulses N) (A₀ : Past N)
    (Ξ : ℕ → Controls → ScalarChart N) (i : ℕ) (r : Controls) :=
  Corner.Complement.weighted B (vectorAt B Ξ i r) (image B p A₀ Ξ (drive B p) i r)

theorem weighted_rate :
    Rate p.H (weightedResponse B p A₀ Ξ) (-(N:ℝ)+(-1-p.L)) :=
  inner (square_rate q hv hl hL hf ch) (inverse_rate q hv hl hu hL hγ ch hf) q.built.1

theorem slope_rate :
    Rate p.H (fun i r => deriv (Ξ i r).b 0) 0 :=
  of_limit (fun _ hε => Drift.speed_limit q hv hl hu hL hγ hf ch hε) p.H

theorem direct_rate :
    Rate p.H (fun i r => pair B (vectorAt B Ξ i r) (drive B p i)) 0 :=
  of_limit (fun _ hε => direct q hv hl hu hL hγ ch hf hε) p.H

def bracket (B : Base N) (p : Pulses N) (A₀ : Past N)
    (Ξ : ℕ → Controls → ScalarChart N) (i : ℕ) (r : Controls) :=
  deriv (massD B (Ξ i r).toRealChart) 0 * pair B (vectorAt B Ξ i r) (drive B p i) +
    massD B (Ξ i r).toRealChart 0 *
      (pair B (Drift.velocity B Ξ i r) (drive B p i) +
       pair B (vectorAt B Ξ i r) (drive B p i)) +
    deriv (Ξ i r).b 0 * weightedResponse B p A₀ Ξ i r

theorem bracket_rate :
    Rate p.H (bracket B p A₀ Ξ) (-p.D₀+3) := by
  have hh := q.built.1
  have h₁ := direct_rate q hv hl hu hL hγ ch hf
  have h₂ := (mass_deriv_rate q hv hl hL hf ch).mul h₁ hh
  have h₃ := (derivative_rate q hv hl hu hL hγ ch hf).add
    (h₁.lower hh (by linarith : -p.L-2 ≤ 0))
  have h₄ := (mass_rate q hv hl hL hf ch).mul h₃ hh
  have h₅ := (slope_rate q hv hl hu hL hγ ch hf).mul
    (weighted_rate q hv hl hu hL hγ ch hf) hh
  exact ((h₂.lower hh (by unfold Pulses.D₀; linarith)).add
    (h₄.lower hh (by unfold Pulses.D₀; linarith))).add
    (h₅.lower hh (by unfold Pulses.D₀; linarith))


end Corner.Fast
