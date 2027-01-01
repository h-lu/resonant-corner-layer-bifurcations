module
public import Resonant.PulseWindow.Values

@[expose] public noncomputable section
namespace Corner.PulseWindow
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


variable {G₀ : ι → Values B}

lemma scaled_norm {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {x : A} (hp : 0 < h) (hx : ‖x‖ < 1) : ‖h • x‖ < h := by
  rw [norm_smul,Real.norm_of_nonneg hp.le]
  exact mul_lt_of_lt_one_right hp hx

lemma small_op (hb : Bounded R G₀) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ i in R.l, ‖(R.h i ^ K)^4 • (G₀ i).op‖ < R.h i := by
  unfold Bounded at hb
  obtain ⟨b,hb'⟩ := eventually_atTop.mp (decay_of_cost hb.operator)
  filter_upwards [eventually_ge_atTop ((b+1)/4)] with K hk
  have hm := norm_small (hb' (4*K-1) (by linarith)) zero_lt_one
  filter_upwards [hm,R.pos] with i hi hp
  rw [← to_power hp,show 4*K = 1 + (4*K-1) by ring,Real.rpow_add hp,
    Real.rpow_one,mul_smul]
  exact scaled_norm hp hi

structure Suitable (d : Values B) (h δ r : ℝ) : Prop where
  tested : d.tested δ r
  good : ∀ x : ℝ, |x| ≤ r → d.valid δ x
  size : ∀ x : ℝ, |x| ≤ r → ‖d.input δ x‖ < h

lemma suitable (hb : Bounded R G₀) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ T : ℝ in atTop, ∀ᶠ i in R.l,
      Suitable (G₀ i) (R.h i) (R.h i ^ K) (R.h i ^ T) := by
  have hr := rates hb
  have ho := small_op hb
  unfold Bounded at hb
  obtain ⟨b,hb'⟩ := eventually_atTop.mp (choose_size hb.operator hb.vec hb.residual)
  filter_upwards [hr,ho,eventually_ge_atTop (b/4)] with K hk ho he
  have hs := hb' (4*K) (by linarith)
  have ha := Isolate.small (hs.drive_cost.smul (narrowed (inv_power R (4*K)))) 1 zero_lt_one
  filter_upwards [tests hb hk,narrow_iff.mp hs.valid,narrow_iff.mp ha] with T hr hg ha
  filter_upwards [hr,boxes_iff.mp hg,boxes_iff.mp ha,ho,R.pos] with i hi hg ha ho hp
  refine ⟨hi,fun x hx => ?_,fun x hx => ?_⟩
  · unfold Values.valid
    rw [← to_power hp]
    exact hg x hx
  · rw [Values.input,Quadratic.input,Prod.norm_def]
    refine max_lt ho ?_
    rw [← to_power hp]
    simpa only [narrow,one_mul,Real.rpow_one] using ha x hx

def axis (σ : ι → ℝ) (i : ι) := (σ i,(0:ℝ))

def germsAt (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (A₀ : Past N) (J : ℕ → ℕ) (I : ι → ℕ) (π₀ : ι → ControlLine)
    (w : ι × ℝ × ℝ) := onLine B V W₀ p A₀ J (I w.1) (π₀ w.1) w.2

variable (hv : Calibrated v) (hI : Tendsto I R.l atTop) (hH : ∀ i, R.h i = p.H (I i))
  (π₀ : ι → ControlLine) (ht : Cost R true σ)
include q₀ hv hI hH ht

theorem bounds (hu : Reference v B.d D U) (hγ : 0 < γ) :
    Bounded (expand R (axis σ)) (germsAt B V W₀ p A₀ J I π₀) := by
  have hf := (travel q₀ hv hI hH π₀ ht).level_small
  simp only [hH] at hf
  have hw := path_germ (vec q₀ hv hI hH π₀ ht 0 0).base
  have ht' := (error_fields q₀ hv hI hH (flat_zero ht) π₀ 0 0).base
  exact ⟨expand_iff.mpr ((near_frame q₀ hv hI hH π₀ ht).mono fun _ h =>
      h.mono fun _ h' => h'.oriented.2),
    path_germ (mass_path q₀ hv hI hH π₀ ht 0),
    path_germ (inverse_mass_path q₀ hv hI hH π₀ ht 0),
    cost_germ ((eigen_path q₀ hv hI hH π₀ ht 0).reg.mono fun _ h => h.continuousAt) hf,
    path_germ (op_path q₀ hv hI hH π₀ ht 0),hw,
    cost_germ (ht'.reg.mono fun _ h => h.continuousAt)
      (error_flat q₀ hv hI hH (flat_zero ht) π₀ hu hγ),dual_cost (pair B) hw⟩


end Corner.PulseWindow
