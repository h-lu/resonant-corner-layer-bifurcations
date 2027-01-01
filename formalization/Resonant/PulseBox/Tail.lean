module
public import Resonant.PulseBox.Spatial

@[expose] public noncomputable section
namespace Corner.PulseBox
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

open PulseTrack Corner.Germ
variable {δ₀ : ℝ} {ξ : ℝ × ℝ}

variable {X₀ : ι → ℝ}

open PulseWindow
variable {w₀ : (ℝ × ℝ) × ℝ}


def tail (d : Values B) (δ : ℝ) :=
  d.op (-((2:ℝ) • (d.profile δ 0 * deriv (d.profile δ) 0)))

lemma analytic (d : Values B) (hg : d.valid δ₀ a) :
    ContDiffAt ℝ ω (d.profile δ₀) a :=
  wave_smooth (A := fun _ => d.op) (v' := fun _ => d.vec) (e := fun _ => d.err)
    (f := id) hg contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_id

lemma correction_deriv (d : Values B) (hg : ∀ᶠ x in 𝓝 (0:ℝ), d.valid δ₀ x)
    (y : B.d.closed) :
    deriv (fun x => (d.profile δ₀ x - x • d.vec) y) 0 = tail d δ₀ y := by
  have he : (fun x => (d.profile δ₀ x - x • d.vec) y) =ᶠ[𝓝 (0:ℝ)]
      fun x => d.op (-(d.err + d.profile δ₀ x ^ 2)) y :=
    hg.mono fun _ h => congrArg (fun u : X B => u y) (fixed_iff.mp (solves_graph h))
  have hw := ((analytic d hg.self_of_nhds).differentiableAt (by simp)).hasDerivAt
  have hh := d.op.hasFDerivAt.comp_hasDerivAt 0 (((deriv_sq hw).const_add d.err).neg)
  have hd := (ContinuousMap.evalCLM ℝ y : X B →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hh
  exact he.deriv_eq.trans hd.deriv

namespace Sample
variable (s : Sample R B V W₀ p A₀ J γ K T I π₀ σ) (hv : Calibrated v)
include s

lemma zero : ∀ᶠ i in R.l, |(0:ℝ)| < p.H (I i) ^ T := by
  filter_upwards [R.pos] with i hi
  rw [abs_zero,← s.scale]
  exact Real.rpow_pos_of_pos hi _

include q₀ hv
lemma sensitivity : Cost R false (fun i =>
    deriv ((onLine B V W₀ p A₀ J (I i) (π₀ i) (axis σ i)).profile (p.H (I i)^K)) 0) := by
  have hw := s.profile q₀ hv (X₀ := fun _ => 0) s.zero 1
  apply (hw.next (Cost.const R ((0:ℝ × ℝ),(1:ℝ)))).val.congr
  filter_upwards [hw.reg] with i hi
  have ht := (hi.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_const (0:ℝ) (axis σ i)).prodMk (hasDerivAt_id' (0:ℝ)))
  exact ht.deriv

theorem tiny (hu : Reference v B.d D U) (hγ : 0 < γ) :
    Cost R true (fun i => (onLine B V W₀ p A₀ J (I i) (π₀ i) (axis σ i)).profile
      (p.H (I i)^K) 0) ∧
    Cost R true (fun i => tail (onLine B V W₀ p A₀ J (I i) (π₀ i) (axis σ i)) (p.H (I i)^K)) := by
  let W := fun i => (onLine B V W₀ p A₀ J (I i) (π₀ i) (axis σ i)).profile (p.H (I i)^K)
  have ha := (s.op q₀ hv 0).val
  have he := error_flat q₀ hv s.index s.scale s.time π₀ hu hγ
  have hx := apply_right ha he
  have hw : Cost R true (fun i => W i 0) := by
    apply Cost.of_le (Rate.prod (Rate.const R (show 0 ≤ (2:ℝ) by norm_num)) hx
      (Eventually.of_forall fun _ => norm_nonneg _))
    filter_upwards [s.entry (X₀ := fun _ => 0) s.zero] with i hi
    have hg := (good hi).small
    simp only [amps,drive,zero_smul,zero_sub,norm_neg] at hg
    unfold W Values.profile RankOne.wave drive
    rw [zero_smul,zero_sub]
    exact hg
  refine ⟨hw,?_⟩
  exact apply_right ha ((Cost.zero R true).sub ((hw.mul (s.sensitivity q₀ hv)).smul
    (Cost.const R (2:ℝ))) |>.congr (g := fun i => -((2:ℝ) • (W i 0 * deriv (W i) 0)))
    (Eventually.of_forall fun _ => (zero_sub _).symm))

end Sample


end Corner.PulseBox
