module
public import Resonant.Falloff.Partial

@[expose] public noncomputable section
namespace Corner.Falloff
open Set Filter Topology Metric MeasureTheory TopologicalSpace NormalODE
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g u a : Line} {v : Normal} {M : Cylinder}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {l q : ℤ}

open Envelope
variable {A B R D σ τ : ℝ}


lemma growth (hv : Calibrated v) (b : ℝ) :
    ∃ R ≥ 0, ∀ z : ℝ, R ≤ |z| → b^2 + 1 ≤ 2*v.lower z + v.a := by
  obtain ⟨C,hC,h⟩ := hv.lower.2.2
  exact ⟨b^2+1+C+|v.a|,by positivity,fun z hz => by
    linarith [abs_le.mp (h z),neg_abs_le v.a,abs_nonneg v.a,sq_nonneg b]⟩

lemma side (hσ : Side σ) (hτ : Side τ) (hu : ShiftedSolve v.lower f u v.a)
    (hC : 0 < C) (hb : 0 < b) (hR : 0 ≤ R)
    (h₁ : ∀ z : ℝ, R ≤ |z| → b^2 + 1 ≤ 2*v.lower z + v.a)
    (h₂ : ∀ z, |u z| ≤ C) (h₃ : ∀ z, |f z| ≤ C * Real.exp (-(b*|z|))) :
    ∀ t, R ≤ t → τ*u (σ*t) ≤ (C * Real.exp (b*R)) * Real.exp (-b*t) := by
  let g := fun s => τ * u (σ*s)
  have hs : ContDiff ℝ 2 g := contDiff_const.mul (hu.1.comp (contDiff_const.mul contDiff_id))
  apply Decay.forced_bound (P := fun s => 2*v.lower (σ*s)+v.a) (f := fun s => τ*f (σ*s))
    hs hC hb hR
  · intro t
    refine (le_abs_self _).trans ?_
    rw [show g t = τ*u (σ*t) by rfl,abs_mul,hτ.abs,one_mul]
    exact h₂ _
  · intro t
    have hd : deriv (deriv g) t = τ * iteratedDeriv 2 u (σ*t) := by
      rw [show deriv (deriv g) = iteratedDeriv 2 g by simp [iteratedDeriv_succ]]
      unfold g
      simp only [iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_mul hu.1,sq,hσ.sq,one_mul]
    rw [hd,← hu.2.2 (σ*t)]
    unfold g Corner.A
    ring
  · intro t ht
    exact h₁ _ (by rwa [hσ.arg (hR.trans ht)])
  intro t ht
  refine (le_abs_self _).trans ?_
  rw [abs_mul,hτ.abs,one_mul]
  simpa only [hσ.arg (hR.trans ht),neg_mul] using h₃ (σ*t)


end Corner.Falloff
