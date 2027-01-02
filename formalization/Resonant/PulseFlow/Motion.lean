module
public import Resonant.PulseFlow.Confinement
public import Resonant.Separation.Restriction

@[expose] public noncomputable section
namespace Corner.PulseFlow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s h κ γ L K ε η : ℝ} {x y : E N}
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

def drift (R : Regime ι) (P₁ : ι → ℝ → X B) (Λ : ι → Line) (P₂ : ι → ℝ → X B) :=
  ∀ᶠ i in R.l, Mixed.Stable (centerOp (P₁ i 0) (Λ i 0) (P₂ i 0))

lemma flat_motion
    (hl : FamilyLine R (fun i => P₁ i 0) (fun i => Λ i 0) (fun i => P₂ i 0) α)
    (he : ∀ᶠ i in R.l, ∀ᶠ t in 𝓝 (0:ℝ), Fixed (P₁ i t) (Λ i t) (P₂ i t) ∧
      pair B (P₂ i t) (P₂ i t) = 1)
    (hp : ∀ᶠ i in R.l, DifferentiableAt ℝ (P₁ i) 0)
    (ha : ∀ᶠ i in R.l, DifferentiableAt ℝ (Λ i) 0)
    (hv : ∀ᶠ i in R.l, DifferentiableAt ℝ (P₂ i) 0)
    (hd : drift R P₁ Λ P₂)
    (hs : Cost R true (fun i => deriv (P₁ i) 0 * P₂ i 0)) :
    Cost R true (fun i => deriv (Λ i) 0) ∧ Cost R true (fun i => deriv (P₂ i) 0) := by
  have hm := (((hl.sep.and he).and hp).and (ha.and hv)).mono fun _ h =>
    Mixed.motion h.1.1.1 h.1.1.2 h.1.2 h.2.1 h.2.2
  let C := fun i => centerOp (P₁ i 0) (Λ i 0) (P₂ i 0)
  have hc : Cost R false (fun i => (C i).inverse) :=
    Cost.of_le (Rate.const R (show 0 ≤ ‖(ContinuousLinearMap.id ℝ (X B)).inverse‖ + 1 by
      positivity)) (hd.mono fun _ hi => hi.2)
  have hn := (Cost.zero R true).sub hs
  refine ⟨(pair_right hl.vec hs).congr (hm.mono fun _ hi => hi.1),
    (apply_right hc (hl.acts hn)).congr ?_⟩
  filter_upwards [hm,hd] with i hi h
  rw [zero_sub]
  exact (h.1.inverse_apply_eq.mpr hi.2.symm).symm

abbrev potential (B : Base N) (R : Regime ι) (f : ι → RealPath N) (z : ι × ℝ) (a : ℝ) :=
  potD B ((f z.1).data a) ((f z.1).ref a) (R.h z.1) z.2

abbrev frequency (R : Regime ι) (f : ι → RealPath N) (z : ι × ℝ) (a : ℝ) :=
  freqD (R.h z.1) ((f z.1).graph a) z.2

abbrev direction (B : Base N) (f : ι → RealPath N) (z : ι × ℝ) (a : ℝ) :=
  vecD B ((f z.1).graph a) z.2

def StableOn (B : Base N) (R : Regime ι) (f : ι → RealPath N) (p : ℝ) :=
  drift (during R p) (potential B R f) (frequency R f) (direction B f)

lemma smul_op {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {C : ι → M} (hf : Cost R true α) (hz : Cost R false C) :
    Cost R true (fun i => α i • C i) :=
  Cost.of_le (Rate.prod hz hf (Eventually.of_forall fun _ => norm_nonneg _))
    (Eventually.of_forall fun i => (norm_smul (α i) (C i)).trans_le (mul_comm ..).le)

lemma stable (s : Separation.Source B R L γ T pwr f₀) :
    ∀ᶠ P in atTop, StableOn B R f₀ P := by
  have hc := Separation.narrow_cost (inv_time R s.power 0).base.val
  have hq : Cost (narrow R) true (fun z => frequency R f₀ z 0) := by
    simp only [frequency,freqD,div_eq_mul_inv]
    exact s.slope.mul hc
  have hg := Separation.narrow_cost s.line.green_cost
  have ht := (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ (X B))).sub
    (flat_zero (smul_op hq hg))
  rw [sub_zero] at ht
  exact Separation.opens (ht.eventually (stable_id B))



abbrev raw (f : ι → RealPath N) (z : ι × ℝ) (a : ℝ) := ((f z.1).graph a).b z.2

def SourceFlat (B : Base N) (R : Regime ι) (f : ι → RealPath N) (p : ℝ) :=
  Cost (during R p) true
    (fun z => deriv (potential B R f z) 0 * direction B f z 0)

theorem motion (s : Paths B R L γ T pwr f₀) (hd : StableOn B R f₀ pwr)
    (hs : SourceFlat B R f₀ pwr) :
    Cost (during R pwr) true (fun z => deriv (raw f₀ z) 0) ∧
    Cost (during R pwr) true (fun z => deriv (direction B f₀ z) 0) := by
  have he : ∀ᶠ z in (during R pwr).l, ∀ᶠ a in 𝓝 (0:ℝ),
      Fixed (potential B R f₀ z a) (frequency R f₀ z a) (direction B f₀ z a) ∧
      pair B (direction B f₀ z a) (direction B f₀ z a) = 1 := by
    refine over_iff.mpr (s.slices.mono fun i hi t ht => hi.mono fun a ha => ?_)
    have h := (ha t ht).line_at.line.mode
    exact ⟨h.fixed,h.unit⟩
  obtain ⟨h₁,h₂⟩ := flat_motion s.line he
    ((s.potential 0).base.diff.mono fun _ h => h.differentiableAt)
    ((s.freq 0).base.diff.mono fun _ h => h.differentiableAt)
    ((s.vector 0).base.diff.mono fun _ h => h.differentiableAt) hd hs
  have hc := (tame_clock R s.power 0).base.val
  refine ⟨(h₁.mul (hc.mul hc)).congr ?_,h₂⟩
  filter_upwards [(Isolate.move (R := during R pwr) (times_small R s.power)).pos] with z hz
  have h₀ : 0 < timeH (R.h z.1) z.2 := hz
  change deriv (raw f₀ z) 0 = deriv (fun a => raw f₀ z a / (timeH (R.h z.1) z.2)^2) 0 *
    (timeH (R.h z.1) z.2 * timeH (R.h z.1) z.2)
  rw [deriv_div_const,← sq,div_mul_cancel₀ _ (pow_ne_zero _ h₀.ne')]


end Corner.PulseFlow
