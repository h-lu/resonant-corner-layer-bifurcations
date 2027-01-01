module
public import Resonant.SlowTrial.Term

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
open Carrier (Response)
variable {m₀ : ι → ℕ} {p₀ : ℝ} {B₀ : ι → ℝ}

def model (σ : Bool) (S : Scale) (M : Cylinder) (F : Line) (u : Wave) :=
  tensor F (amp σ S M u)

lemma model_pair (hr : Response v (shift σ) p₀ F₀) (S : Scale) (M : Cylinder) (u : Wave) :
    bracket (model σ S M (forcingLine v) u) (model σ S M F₀ u) =
      ((p₀ * SlowMass.density M (amplitude S u):ℝ):ℂ) := by
  rw [model,model,Carrier.separated,← hr.value,amp,SlowMass.shared,Complex.ofReal_mul]

lemma strong (hr : Response v (shift σ) p₀ F₀) (ha : Circular a₀) (M : Cylinder) (h : ℝ) :
    Carrier.Strong v M h
      (output σ v M h (tensor (forcingLine v) a₀) (tensor F₀ a₀)) (tensor F₀ a₀) := by
  have he := Carrier.equation hr.radial ha hr.solves M h
  have ht : tensor F₀ (Carrier.angularError v M h (shift σ) a₀) =
      ((-(shift σ*v.a):ℝ):ℂ) • tensor F₀ a₀ + curvature M h (tensor F₀ a₀) := by
    rw [curvature,Carrier.tensor_x F₀ ha,Carrier.tensor_x F₀ ha.first]
    funext z x
    simp only [tensor,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,Meridian.angular,
      Carrier.angularError,smul_eq_mul]
    push_cast
    ring
  rw [ht] at he
  exact he

lemma model_size (H : Estimates v S M) (hu : Input R v M N U)
    (hr : Response v (shift σ) p₀ F₀) :
    SlowSup.Bound R (-3) (fun i => size S M (R.h i) (model σ S M F₀ (U i))) := by
  obtain ⟨_,hg⟩ := H.ground
  have ht := SlowSource.angular H hu σ hr.radial
  refine strong_size hg.potential ht.base (output_cost σ v M (base_angular H hu σ).base ht) ?_
  exact hu.rapid.mono fun _ hi => strong hr (circular_amp σ S H.smooth hi) M _

lemma output_rapid (hf : rapidWave f) (hw : rapidWave w)
    (σ : Bool) (v : Normal) (M : Cylinder) (h : ℝ) :
    rapidWave (output σ v M h f w) :=
  add_rapid hf (add_rapid (smul_rapid hw _) (smul_rapid (dx_rapid (dx_rapid hw)) _))

lemma form_eq (hv : Calibrated v) (hd : Strip.Valid M h) (hs : S.L.potential = v.lower)
    (hf : rapidWave f) (hw : rapidWave w) (hu : rapidWave u)
    (he : Carrier.Strong v M h (output σ v M h f w) w) (m : ℕ) :
    cylinderForm v M h (degree σ m) u w = bracket u f +
      bracket u ((offset σ v h m:ℂ) • w) + bracket u (curvature M h w) +
      SlowEnergy.change S M h 0 u w := by
  have hk : rapidWave (curvature M h w) := smul_rapid (dx_rapid (dx_rapid hw)) _
  rw [decomposition hv hd hs hu hw,
    Carrier.Strong.apply hs (output_rapid hf hw σ v M h) hw he hu,
    output,bracket_add hu hf (add_rapid (smul_rapid hw _) hk),
    bracket_add hu (smul_rapid hw _) hk,bracket_mul hu hw,bracket_mul hu hw,
    offset,Complex.ofReal_sub,Complex.ofReal_neg]
  ring

end Corner.SlowTrial
