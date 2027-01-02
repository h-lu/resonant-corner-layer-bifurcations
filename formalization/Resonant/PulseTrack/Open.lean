module
public import Resonant.PulseTrack.Smooth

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


def freq (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (J : ℕ → ℕ) (i : ℕ) (j : ControlLine) (z : ℝ × ℝ) :=
  reduced B (coeff V W₀ i j z) (J i) (momentH (p.H i) z)

open PulseInput
include q₀
lemma pot_reg (hs : PulseInput.Band B V (p.H i)) (j : ControlLine)
    {z : ℝ × ℝ} (hz : z ∈ region (p.H i)) :
    ContDiffAt ℝ ∞ (physicalPot B V W₀ p i j) z := by
  refine ((pot_lift q₀ hs j).smooth.contDiffAt ((region _).isOpen.mem_nhds hz)).congr_of_eventuallyEq ?_
  exact ((region _).isOpen.eventually_mem hz).mono fun _ h => pot_eq q₀ hs j h

lemma smooth (hs : PulseInput.Band B V (p.H i)) (j : ControlLine)
    {z : ℝ × ℝ} (hz : z ∈ region (p.H i))
    (hf : ∀ᶠ y in 𝓝 z, framed B V W₀ p J γ i j y) :
    ContDiffAt ℝ ∞ (freq B V W₀ p J i j) z ∧ ContDiffAt ℝ ∞ (wave B V W₀ p J i j) z := by
  have hg := smooth_pair (C₀ := coeff V W₀ i j) (h₀ := momentH (p.H i))
    (hf.mono fun _ h => h.margin) (time_reg _).contDiffAt
    (pot_reg q₀ hs j hz) hf.self_of_nhds
  exact ⟨hg.1.div ((time_reg _).contDiffAt.pow 2)
    (pow_ne_zero _ (positive hs hz).ne'),hg.2.1⟩

variable (hv : Calibrated v) (hI : Tendsto I R.l atTop) (hH : ∀ i, R.h i = p.H (I i))
  (π₀ : ι → ControlLine) (ht : Cost R true σ)
include hv hI hH ht

lemma near_frame :
    ∀ᶠ i in R.l, ∀ᶠ y in 𝓝 (σ i,(0:ℝ)), framed B V W₀ p J γ (I i) (π₀ i) y := by
  filter_upwards [(travel q₀ hv hI hH π₀ ht).frame,buffered q₀ hv hI hH π₀ ht,
    eventual_band q₀.baseline.ref.1 hH (flat_zero ht)] with i hf hg hs
  rw [hH] at hf hg
  have hp := pot_reg q₀ hs.1 (π₀ i) hs.2
  have hr : ∀ᶠ z in 𝓝 (σ i,(0:ℝ)), At B (coeff V W₀ (I i) (π₀ i) z)
      (momentH (p.H (I i)) z) := by
    filter_upwards [(region _).isOpen.eventually_mem hs.2] with z hz
    have hb := Ioo_subset_Icc_self hz
    exact at_base q₀.past q₀.terms hb (hs.1 _ hb) _
  have hs' := (time_reg (p.H (I i))).contDiffAt (x := (σ i,(0:ℝ)))
  have hm := margin_near hr hs'.continuousAt hp.continuousAt hf.margin hg
  exact (smooth_pair hm hs' hp hf).2.2

lemma line :
    FamilyLine R (fun i => physicalPot B V W₀ p (I i) (π₀ i) (σ i,0))
      (fun i => freq B V W₀ p J (I i) (π₀ i) (σ i,0))
      (fun i => wave B V W₀ p J (I i) (π₀ i) (σ i,0))
      (fun i => radius (momentH (p.H (I i)) (σ i,0)) (p.H (I i)^p.L)) := by
  have s := travel q₀ hv hI hH π₀ ht
  have hh := s.reduced_small.bounded
  have hq := radius_cost (flat_zero ht) p.L
  simp only [hH] at hh hq
  exact ⟨(near_frame q₀ hv hI hH π₀ ht).mono fun _ h =>
    at_margin h.self_of_nhds.margin h.self_of_nhds.unit.fixed h.self_of_nhds.unit.norm,
    (potential_fields q₀ hv hI hH (flat_zero ht) π₀ 0 0).base.val,hh,hq⟩

theorem stable :
    ∀ᶠ i in R.l, Mixed.Stable (centerOp (physicalPot B V W₀ p (I i) (π₀ i) (σ i,0))
      (freq B V W₀ p J (I i) (π₀ i) (σ i,0)) (wave B V W₀ p J (I i) (π₀ i) (σ i,0))) := by
  have h := (travel q₀ hv hI hH π₀ ht).reduced_small
  simp only [hH] at h
  have he := ScalarModel.small_smul (E := Operator B) h (line q₀ hv hI hH π₀ ht).green_cost
  have hg := (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ (X B))).sub (flat_zero he)
  rw [sub_zero] at hg
  exact hg.eventually (stable_id B)


end Corner.PulseTrack
