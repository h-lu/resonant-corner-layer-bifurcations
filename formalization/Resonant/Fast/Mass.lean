module
public import Resonant.Fast.Variation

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

lemma emb_mul (u w : X B) : ‖emb B (u*w)‖ ≤ ‖u‖ * ‖emb B w‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [emb_eq (u*w),emb_eq w,ae_restrict_mem B.ok.isOpen.measurableSet] with x hu hw hx
  have hc := subset_closure hx
  rw [hu,hw,extn_eq _ hc,extn_eq _ hc,ContinuousMap.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (u.norm_coe_le_norm _) (norm_nonneg _)

variable {z w' : ℕ → Controls → X B}
lemma inner (hz : Rate H (fun i r => emb B (z i r)) a)
    (hw : Rate H (fun i r => emb B (w' i r)) b) (hh : Down H) :
    Rate H (fun i r => pair B (z i r) (w' i r)) (a+b) :=
  hz.bilin hw hh dotPair

lemma square_rate (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hL : 0 < p.L)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (ch : Charts B p A₀ Ξ γ T₀ pwr) :
    Rate p.H (fun i r => emb B (vectorAt B Ξ i r * vectorAt B Ξ i r)) (-(N:ℝ)) := by
  have hh := q.built.1
  have he := stable hh hf ch
  have ht := ch.vector hh
  refine ((he.mul he hh ht ht).map (emb B)).rate ⟨cap N,cap_pos N,?_⟩
  filter_upwards [vector_bound q hv hl hL ch,Drift.at_zero ch hh] with i hi hs r hr
  refine (emb_mul ..).trans ?_
  rw [vectorAt,pair_one (hs r hr).slice.line_at.unit,mul_one]
  exact hi _ hr

theorem mass_rate (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hL : 0 < p.L)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (ch : Charts B p A₀ Ξ γ T₀ pwr) :
    Rate p.H (fun i r => massD B (Ξ i r).toRealChart 0) (-(N:ℝ)) := by
  have he := inner (unit_rate q.built.1 hf ch) (square_rate q hv hl hL hf ch) q.built.1
  rwa [zero_add] at he


end Corner.Fast
