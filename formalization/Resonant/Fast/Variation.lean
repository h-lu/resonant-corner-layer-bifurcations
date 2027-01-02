module
public import Resonant.Fast.Confine
public import Resonant.Control.Variation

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

lemma mixed (hh : Down p.H) (hf : Freeze v p B.d D U A₀ γ p₀ Ξ)
    (ch : Charts B p A₀ Ξ γ T₀ pwr) (n : ℕ) :
    FlatDeriv p.H (fun i r => iteratedDeriv n (vecD B (Ξ i r).toRealChart) 0) := by
  intro a
  obtain ⟨C,hC,he⟩ := hf.2.2.2 0 n (|a|+1) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [he,ch.slices hh,hh.2.2.eventually (gt_mem_nhds zero_lt_one)]
    with i hi hs ht r u hr hu
  have hp := hh.1 i
  have h₀ : |(0:ℝ)| ≤ p.H i^p₀ / (if n = 0 then 1 else 2) := by
    split_ifs <;> rw [abs_zero] <;> positivity
  obtain ⟨_,_,w,hw,hb⟩ := hi 0 h₀ r u hr hu
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hb
  refine ⟨restrict B w,?_,(sup (restrict_real (B := B) (PulsePrep.cont hw.1))
    (by positivity) hb).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp ht.le (by linarith [le_abs_self a])) hC.le)⟩
  refine (PulsePrep.variation B hw).congr_of_eventuallyEq ?_
  filter_upwards [hs _ _ hr hu,hw.2.2.1] with t ht hw'
  ext x
  have hz := ht.vector_joint
  have h₁ : (fun s => (Ξ i (move r u t)).ψ s x) =ᶠ[𝓝 (0:ℝ)]
      (fun s => vecD B (Ξ i (move r u t)).toRealChart s x) :=
    hz.represent.mono fun _ hh => hh x
  exact ((h₁.iteratedDeriv_eq n).trans
    (LogBounds.post_linear (ContinuousMap.evalCLM ℝ x) hz.smooth n)).symm.trans
      (Locality.read_sample B (PulsePrep.cont hw') x)

lemma stable (hh : Down p.H) (hf : Freeze v p B.d D U A₀ γ p₀ Ξ)
    (ch : Charts B p A₀ Ξ γ T₀ pwr) : FlatDeriv p.H (vectorAt B Ξ) := by
  simpa only [iteratedDeriv_zero] using! mixed hh hf ch 0

lemma tangent (hh : Down p.H) (hf : Freeze v p B.d D U A₀ γ p₀ Ξ)
    (ch : Charts B p A₀ Ξ γ T₀ pwr) : FlatDeriv p.H (Drift.velocity B Ξ) := by
  simpa only [iteratedDeriv_one] using! mixed hh hf ch 1

lemma vector_rate (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hL : 0 < p.L)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (ch : Charts B p A₀ Ξ γ T₀ pwr) :
    Rate p.H (vectorAt B Ξ) (-(N:ℝ)) :=
  (stable q.built.1 hf ch).rate ⟨cap N,cap_pos N,vector_bound q hv hl hL ch⟩

lemma unit_rate (hh : Down p.H) (hf : Freeze v p B.d D U A₀ γ p₀ Ξ)
    (ch : Charts B p A₀ Ξ γ T₀ pwr) :
    Rate p.H (fun i r => emb B (vectorAt B Ξ i r)) 0 := by
  refine ((stable hh hf ch).map (emb B)).rate ⟨1,one_pos,?_⟩
  filter_upwards [Drift.at_zero ch hh] with i hi r hr
  rw [vectorAt,pair_one (hi r hr).slice.line_at.unit,Real.rpow_zero,mul_one]


end Corner.Fast
