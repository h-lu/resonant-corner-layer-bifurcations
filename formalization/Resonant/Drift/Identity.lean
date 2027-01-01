module
public import Resonant.Drift.Modes

@[expose] public noncomputable section
namespace Corner.Drift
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

lemma rate_cont (hs : Virial.Regular d U h) : ContinuousOn (rate d U h) d.closed :=
  hs.drift_cont.sub (continuousOn_const.smul
    (fun _ hx => (hs.space hx).continuousAt.continuousWithinAt))

lemma original_point (hh : 0 < h) (hs : Virial.Regular d U h) (hm : Mode d h (U h) b ψ)
    (hx : x ∈ d.Ω) :
    logD 1 (fun t => P d t (U t) ψ x) h = 2*b*ψ x + rate d U h x * ψ x := by
  have hz := Crossing.changeH_deriv ((hs x (subset_closure hx)).differentiableAt one_ne_zero)
  have hg := (((hasDerivAt_id' h).pow 2).mul_const (-(Lap ψ x))).add (hz.mul_const (ψ x))
  have he := hg.congr_of_eventuallyEq (show (fun t => P d t (U t) ψ x) =ᶠ[𝓝 h] _ from by
    filter_upwards [lt_mem_nhds hh] with t hp
    simp only [P,Lin,Z,Pi.add_apply,Pi.pow_apply]
    field_simp)
  have ha : -(h^2) * Lap ψ x + Z d U h x * ψ x = b*ψ x := by
    refine Eq.trans ?_ (hm.2.2 x hx)
    rw [P,Lin,Z]
    field_simp
  rw [RefBuild.log_one he.differentiableAt,he.deriv,rate,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Virial.drift_eq hs (subset_closure hx)]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  linear_combination 2*ha

lemma original (hd : Geometry d) (hh : 0 < h) (hs : Virial.Regular d U h)
    (hm : Mode d h (U h) b ψ) :
    speedForm d U h ψ = 2*b + PulsePrep.meanSq d (rate d U h) ψ := by
  have he := PulsePrep.sq_int hd hm.1 (rate_cont hs)
  have ha := (PulsePrep.mass_int hd hm.1).const_mul (2*b)
  have h₁ : (∫ x in d.Ω, (2*b) * ψ x^2) = 2*b := by
    rw [integral_const_mul,Counting.normalized hm,mul_one]
  rw [speedForm,Pairing,PulsePrep.meanSq,← h₁,← integral_add ha he]
  apply setIntegral_congr_fun hd.isOpen.measurableSet
  intro x hx
  dsimp only
  rw [original_point hh hs hm hx]
  ring

lemma open_slices (s₀ : Charts B p A₀ Ξ γ T₀ pwr) (hh : Down p.H) :
    ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∀ᶠ t in 𝓝 (0:ℝ),
      let w := move r u t
      near B (p.dataAt B.d w) (adjusted p B.d A₀ i w) (Ξ i w).toRealChart (p.H i) p.L T₀ := by
  filter_upwards [indexed_iff.mp (s₀.paths hh).slices] with i hi r u hr hu
  let j : ControlLine := (⟨r,hr⟩,⟨u,hu⟩)
  filter_upwards [hi j] with t ht
  have hp := Real.rpow_pos_of_pos (hh.1 i) pwr
  have hk : ∀ᶠ s in 𝓝 (0:ℝ), s ∈ Icc (-(p.H i^pwr)) (p.H i^pwr) :=
    Icc_mem_nhds (neg_lt_zero.mpr hp) hp
  exact hk.mono fun s hs => ht s hs

end Corner.Drift
