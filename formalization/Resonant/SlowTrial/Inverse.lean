module
public import Resonant.SlowTrial.Graph

@[expose] public noncomputable section
namespace Corner.SlowTrial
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
open SlowMass (density)
open Carrier (Response)
variable {m₀ : ι → ℕ} {p₀ : ℝ} {B₀ : ι → ℝ}

lemma small_change (H : Estimates v S M) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, rapidWave u →
      ‖SlowEnergy.change S M h 0 u u‖ ≤ (1/2)*size S M h u^2 := by
  have ht := ((SlowEnergy.root_zero.pow 9).const_mul (price M))
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at ht
  filter_upwards [Strip.valid H.smooth,H.regular 0,ht.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with h hd he ht u hu
  refine (he.change_bound le_rfl H.smooth hd hu hu).trans ?_
  rw [mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right ht (mul_self_nonneg _)

theorem inverse_size (H : Estimates v S M) (hu : Controlled R d U) (hf : Controlled R d V)
    (he : ∀ᶠ i in R.l, CInverse v M (R.h i) (N i) (V i) (U i)) :
    SlowSup.Bound R d (fun i => size S M (R.h i) (U i)) := by
  obtain ⟨_,hg⟩ := H.ground
  apply graph_bound S M hu hf
  filter_upwards [hu.rapid,hf.rapid,he,R.down.eventually (Strip.valid H.smooth),
    R.down.eventually (small_change H)] with i hi hj hk hd hs
  apply size_bound hi hj
  have ha := hk.2.1 _ hi
  rw [decomposition H.cal hd hg.potential hi hi,SlowMass.self hi,← Complex.ofReal_pow,
    ← Complex.ofReal_mul] at ha
  have hb := congrArg Complex.re ha
  simp only [Complex.add_re,Complex.ofReal_re] at hb
  have hc := (Complex.abs_re_le_norm _).trans (hs _ hi)
  linarith only [hb,(abs_le.mp hc).1,mul_nonneg (sq_nonneg (R.h i*(N i:ℝ)))
    (sq_nonneg (waveNorm (U i)))]

lemma change_cost (H : Estimates v S M) (hu : ∀ᶠ i in R.l, rapidWave (U i))
    (hv : ∀ᶠ i in R.l, rapidWave (V i))
    (hs : SlowSup.Bound R e₁ (fun i => size S M (R.h i) (U i)))
    (ht : SlowSup.Bound R e₂ (fun i => size S M (R.h i) (V i)))
    (hd : d ≤ 9 + e₂ + e₁ := by omega) :
    SlowSup.Bound R d (fun i => ‖SlowEnergy.change S M (R.h i) 0 (U i) (V i)‖) := by
  refine ((((SlowSup.Bound.pow R 9).scale (price_nn M)).mul ht).mul' hs hd).mono
    (fun _ => norm_nonneg _) ?_
  filter_upwards [R.down.eventually (Strip.valid H.smooth),R.down.eventually (H.regular 0),
    hu,hv] with i hi hj hk hl
  exact hj.change_bound le_rfl H.smooth hi hk hl

end Corner.SlowTrial
