module
public import Resonant.PulseTrack.Travel

@[expose] public noncomputable section
namespace Corner.PulseTrack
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
open PulseCoeff Up ParamTrace
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
open PulseInput
variable {Z Z' f₀' g₀' : ι → X B} {γ₀ : ℝ} {flat : Bool}


namespace Travel
variable (s : Travel R B Y I σ L γ Z)
include s

lemma on_axis (hu : ∀ᶠ i in R.l, UnitAt B (Y i) (timeH (R.h i) (σ i)) (I i) (Z' i)) :
    Cost R false Z' ∧ ∃ g : ι → X B, Cost R true g ∧
      ∀ᶠ i in R.l, Forced (potential B (Y i) (R.h i)) (Z' i) (g i) := by
  have hq := s.drift.bounded.add s.size
  simp only [sub_add_cancel] at hq
  have hx := fixed_cost hq s.reduced_small.bounded (hu.mono fun _ h => ⟨h.fixed,h.norm⟩)
  refine ⟨hx,_,(mult_cost s.reduced_small hx).sub (s.drift.mul hx),?_⟩
  filter_upwards [hu] with i h
  have ha : Forced (potential B (Y i) (timeH (R.h i) (σ i))) (Z' i)
      (reduced B (Y i) (I i) (timeH (R.h i) (σ i)) • Z' i) := h.fixed
  simpa only [← neg_sub (potential B (Y i) (timeH (R.h i) (σ i))) (potential B (Y i) (R.h i)),
    neg_mul,← sub_eq_add_neg] using ha.change (potential B (Y i) (R.h i))

lemma motion (hu : ∀ᶠ i in R.l, UnitAt B (Y i) (timeH (R.h i) (σ i)) (I i) (Z' i) ∧
    0 ≤ pair B (Z i) (Z' i)) : Cost R true (fun i => Z' i - Z i) := by
  obtain ⟨hw,g,hg,he⟩ := s.on_axis (hu.mono fun _ h => h.1)
  have hc : Cost R true (fun i => reduced B (Y i) (I i) (R.h i)) := by
    simpa only [reduced,div_eq_mul_inv] using s.small.mul (inv_sq R)
  have hf := mult_cost hc s.vector_size
  have hr : Cost R true (fun i => residualPart (Z i) (Z' i)) := by
    apply s.orth (hg.sub (hf.smul (pair_right s.vector_size hw)))
    filter_upwards [he,s.initial] with i h₁ h₂
    exact ⟨residual_orth h₂.mode.unit _,h₁.sub (Forced.smul h₂.mode.fixed _)⟩
  apply Forced.gain s.size (hg.sub hf) _ ((he.and s.initial).mono fun _ h =>
    h.1.sub h.2.mode.fixed)
  apply Cost.of_le ((hr.clm (emb B)).smul (Cost.const R (2:ℝ)))
  filter_upwards [hu,s.initial] with i h₁ h₂
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact residual_near h₂.mode.unit h₁.1.norm h₁.2

lemma moment (hu : ∀ᶠ i in R.l, UnitAt B (Y i) (timeH (R.h i) (σ i)) (I i) (Z' i) ∧
    0 ≤ pair B (Z i) (Z' i)) : ∀ᶠ i in R.l, R.h i ^ γ / 2 < Isolate.moment (Z' i) := by
  have hm := moment_change s.vector_size (s.motion hu)
  filter_upwards [s.initial,Isolate.small hm γ (show (0:ℝ) < 1/2 by norm_num)] with i h₁ h₂
  have hh : R.h i ^ γ ≤ Isolate.moment (Z i) := h₁.moment
  rw [Real.norm_eq_abs] at h₂
  linarith only [hh,(abs_lt.mp h₂).1]

theorem frame :
    ∀ᶠ i in R.l, Isolate.Frame B (Y i) (timeH (R.h i) (σ i)) (I i) (R.h i ^ L) (R.h i ^ γ) := by
  let r := fun i => timeH (R.h i) (σ i)
  let P := fun i w => UnitAt B (Y i) (r i) (I i) w ∧ 0 ≤ pair B (Z i) w
  let W := fun i => if hk : ∃ w, P i w then hk.choose else 0
  have hu : ∀ᶠ i in R.l, P i (W i) := by
    filter_upwards [s.margin] with i h'
    have hk : ∃ w, P i w := Isolate.orient h'.reg (I i) (Z i)
    rw [show W i = hk.choose from dite_eq_left hk]
    exact hk.choose_spec
  filter_upwards [s.margin,hu,R.pos,s.moment (Z' := W) hu] with i hm huv hp hh
  have hq := Real.rpow_pos_of_pos hp γ
  have he' := vector_eq hm (v := W i) ⟨huv.1,(half_pos hq).trans hh⟩
  exact ⟨hm,he'.symm ▸ huv.1,by rw [he']; exact hh,hq⟩

end Travel


end Corner.PulseTrack
