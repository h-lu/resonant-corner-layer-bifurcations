module
public import Resonant.SlowParseval.Series

@[expose] public noncomputable section
namespace Corner.SlowParseval
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}
open Strip
open Rungs (Ground weight_nn)
open Words (cell comm slope)
variable {I J : Axis} {F G : Strip.Field} {q s D : ℝ} {p : Plane}
open SlowEnergy (angle size speed root_pos size_nn wave_le vertical)
open SlowEnergy renaming root → tenth
open Orbit
variable {φ : Orbit.Plane → ℂ}
open Away (Regime)
variable {ι : Type} {R : Regime ι} {X Y Z : ι → ℝ} {d e₁ e₂ : ℤ} {U V W : ι → Wave} {N : ι → ℕ}
open SlowSup GroundSlice SmallBand
open GroundBand (margin margin_pos)
open SlowEnergy (Thin price price_nn)
open SlowProject
open Carrier (Radial Circular forcingLine)
variable {F₀ G₀ : Line} {a₀ a₁ : ℝ → ℂ} {D₀ D₁ : ι → ℝ → ℂ} {P Q : ι → Wave}
open SlowSource
open Carrier (Response)
variable {m₀ : ι → ℕ} {p₀ : ℝ} {B₀ : ι → ℝ}
open SlowTrial (degree offset)
open Centers (drift drift_pos energy_eq)
variable {e₀ : ℕ → Wave} {B₁ : HilbertBasis ℕ ℂ Meridian.H} {D₀' : Realization v M h m}

def Small (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (δ : ℝ) (f : Wave) :=
  ∀ (j : ℕ) a e, COrdered v M h m j a → |a| ≤ δ → CMode v M h m a e →
    (j:ℝ) * ‖bracket e f‖ ≤ h^8

lemma alternative (D : Realization v M h m) (hδ : 0 < δ)
    (hz : Gap v M h m) (hf : Small v M h m δ f) (hu : Quartic.Solves v M h m f u)
    (ho : COrdered v M h m (i+1) a) (he : CMode v M h m a e) :
    ((i:ℝ)+1) * ‖bracket e u‖ ≤ 1 ∨ ‖bracket e u‖ ≤ δ⁻¹ * ‖bracket e f‖ := by
  have hb := congrArg (‖·‖) (Quartic.scalar D he hu)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at hb
  rcases le_total |a| δ with ha|ha
  · left
    have hs := hf _ _ _ ho ha he
    have hl := hz _ _ he
    rw [← hb,Nat.cast_add,Nat.cast_one,mul_left_comm] at hs
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact hs.trans hl.le)
      ((by positivity : 0 ≤ h^8).trans_lt hl)
  right
  rw [le_inv_mul_iff₀ hδ,← hb]
  exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)

theorem estimate (D : Realization v M h m) (hr : Meridian.Regular D.prob) (hδ : 0 < δ)
    (hz : Gap v M h m) (hf : rapidWave f) (ht : Small v M h m δ f)
    (hu : Quartic.Solves v M h m f u) :
    waveNorm u ≤ Real.sqrt (total + (δ⁻¹)^2 * (waveNorm f * waveNorm f)) := by
  obtain ⟨E⟩ := resolve D.prob
  choose e he hu' using D.entry E hr
  have ho := D.ordered E he (orth_fields E.basis hu')
  have hh := sum_bound hu.1 hf hu' (fun i => alternative D hδ hz ht hu (ho i) (he i))
  rw [one_pow,one_mul,sq (waveNorm f)] at hh
  exact (Real.le_sqrt (wave_nonneg _) ((sq_nonneg _).trans hh)).mpr hh

theorem bound (H : Estimates v S M) (hδ : 0 < δ) (hd : d ≤ 0)
    (hz : ∀ᶠ i in R.l, Gap v M (R.h i) (N i)) (hf : Controlled R d U)
    (ht : ∀ᶠ i in R.l, Small v M (R.h i) (N i) δ (U i))
    (hu : ∀ᶠ i in R.l, CInverse v M (R.h i) (N i) (U i) (W i)) :
    Controlled R d W := by
  obtain ⟨_,hs⟩ := H.ground
  have hb := (SlowSup.Bound.const R total_nn).lower (show d+d ≤ 0 by omega)
  refine ⟨hu.mono fun _ hi => hi.1,
    (hb.add ((hf.norm.mul hf.norm).scale (sq_nonneg δ⁻¹))).sqrt.mono
      (fun _ => wave_nonneg _) ?_⟩
  filter_upwards [R.down.eventually (Strip.valid H.smooth),hz,hf.rapid,ht,hu]
    with i hi hj hk hl hm
  exact estimate ((hi.bound S).data hs.potential _) (Orbit.regular _ _) hδ hj hk hl ⟨hm.1,hm.2.1⟩

end Corner.SlowParseval
