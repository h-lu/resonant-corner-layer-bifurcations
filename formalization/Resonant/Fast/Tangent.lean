module
public import Resonant.Fast.Differential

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

lemma global_factor (q : PulsePrep.Stage v d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hd : Geometry d) (hl : Label d D) :
    ∃ C > 0, ∀ᶠ i in atTop, ∀ r, Box r → SupLE d (Drift.adjustedRate p d A₀ i r) (C/p.H i) := by
  obtain ⟨b,hb,he⟩ := Drift.global hd q.baseline.ref.2.2.1
  have hh := q.built.1
  refine ⟨b+8,by positivity,?_⟩
  filter_upwards [(FiniteMean.center_limit hh).eventually (he.and RefBuild.small),
    Drift.frozen_bound q hd hl] with i hi hk r hr x hx
  have ht := hh.1 i
  have h₁ := hk r hr x hx
  rw [Pi.sub_apply] at h₁
  rw [add_div]
  refine le_trans (abs_sub_abs_le_abs_sub _ _ |>.trans h₁ |>.trans ?_ |>
    sub_le_iff_le_add.mp) (by rw [add_comm]; exact add_le_add (hi.1 _ hx) le_rfl)
  rw [le_div_iff₀ ht]
  nlinarith [hi.2.2]

theorem velocity_rate (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hl : Label B.d D) (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (ch : Charts B p A₀ Ξ γ T₀ pwr) :
    Rate p.H (fun i r => emb B (Drift.velocity B Ξ i r)) (-p.L-1) := by
  have hh := q.built.1
  obtain ⟨C,hC,he⟩ := global_factor q B.ok hl
  refine ((tangent hh hf ch).map (emb B)).rate ⟨2*C,by positivity,?_⟩
  filter_upwards [he,Drift.at_zero ch hh] with i hi hs r hr
  have hp := hh.1 i
  have h₀ := hs r hr
  have hb := (frame_bound h₀).trans (sup h₀.scaled (by positivity) (hi _ hr))
  refine le_of_mul_le_mul_left (hb.trans_eq ?_) (by positivity)
  rw [Real.rpow_sub hp,Real.rpow_neg hp.le,Real.rpow_one]
  have ht := Real.rpow_pos_of_pos hp p.L
  field_simp

lemma mass_deriv (hv : DifferentiableAt ℝ (vecD B Φ) 0) :
    deriv (massD B Φ) 0 =
      3 * pair B (deriv (vecD B Φ) 0) (vecD B Φ 0 * vecD B Φ 0) := by
  have he := PulsePrep.general_product (pair B) hv.hasDerivAt (hv.hasDerivAt.mul hv.hasDerivAt)
  refine he.deriv.trans ?_
  simp only [map_add,Pi.mul_apply,mul_comm (deriv (vecD B Φ) 0),
    ← Folds.pair_mul (vecD B Φ 0) (vecD B Φ 0) (deriv (vecD B Φ) 0),
    Folds.pair_comm (vecD B Φ 0 * vecD B Φ 0)]
  ring

theorem mass_deriv_rate (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hL : 0 < p.L)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (ch : Charts B p A₀ Ξ γ T₀ pwr) :
    Rate p.H (fun i r => deriv (massD B (Ξ i r).toRealChart) 0) (-p.L-1 + -(N:ℝ)) := by
  have hh := q.built.1
  have h₀ := inner (velocity_rate q hl hf ch) (square_rate q hv hl hL hf ch) hh
  have he := (Rate.fixed p.H (3:ℝ)).mul h₀ hh
  rw [zero_add] at he
  refine he.congr ?_
  filter_upwards [Drift.open_slices ch hh] with i hi r u hr hu
  filter_upwards [hi r u hr hu] with t ht
  exact mass_deriv ht.vector


end Corner.Fast
