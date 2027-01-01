module
public import Resonant.SlowTrial.Inverse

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

def degree (σ : Bool) (m : ℕ) := if σ then 2*m else 0
def shift (σ : Bool) : ℝ := if σ then 4 else 0
def offset (σ : Bool) (v : Normal) (h : ℝ) (m : ℕ) :=
  (h * degree σ m)^2 - shift σ * v.a

lemma offset_le (σ : Bool) (hh : 0 < h) (hc : |SlowSpan.center v h m| ≤ h/2) :
    |offset σ v h m| ≤ 2*h := by
  cases σ
  · simpa [offset,degree,shift] using hh.le
  have he : offset true v h m = 4 * SlowSpan.center v h m := by
    simp only [offset,degree,shift,ite_true,SlowSpan.center]
    push_cast
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith only [hc]

lemma offset_cost (σ : Bool) (hc : ∀ᶠ i in R.l, |SlowSpan.center v (R.h i) (N i)| ≤ R.h i / 2) :
    SlowSup.Bound R 10 (fun i => |offset σ v (R.h i) (N i)|) :=
  ((SlowSup.Bound.height R).scale (by norm_num : (0:ℝ) ≤ 2)).mono
    (fun _ => abs_nonneg _) ((R.pos.and hc).mono fun _ hi => offset_le σ hi.1 hi.2)

lemma scaled (hu : Controlled R e₁ U) (hb : SlowSup.Bound R e₂ (fun i => |B₀ i|))
    (hd : d ≤ e₂ + e₁ := by omega) :
    Controlled R d (fun i => (B₀ i:ℂ) • U i) := by
  refine ⟨hu.rapid.mono fun _ hi => smul_rapid hi _,(hb.mul' hu.norm hd).congr ?_⟩
  filter_upwards [hu.rapid] with i hi
  rw [Trial.wave_smul hi,Complex.norm_real,Real.norm_eq_abs]

lemma fixed (hu : Controlled R d U) (c : ℝ) :
    Controlled R d (fun i => (c:ℂ) • U i) :=
  scaled hu (SlowSup.Bound.const R (abs_nonneg c))

def curvature (M : Cylinder) (h : ℝ) (u : Wave) :=
  ((-((h*M.ρ)^2):ℝ):ℂ) • dx (dx u)

lemma curvature_cost (M : Cylinder) (hu : Angular R (-3) U) :
    Controlled R 5 (fun i => curvature M (R.h i) (U i)) := by
  have ha := SlowSup.Bound.height R
  have hb : SlowSup.Bound R 20 (fun i => |-((R.h i*M.ρ)^2)|) := by
    refine ((ha.mul ha).scale (sq_nonneg M.ρ)).congr (Eventually.of_forall fun i => ?_)
    rw [abs_neg,abs_of_nonneg (sq_nonneg _)]
    ring
  exact scaled hu.step.step.base hb

def output (σ : Bool) (v : Normal) (M : Cylinder) (h : ℝ) (f w : Wave) :=
  f + (((-(shift σ*v.a):ℝ):ℂ) • w + curvature M h w)

lemma output_cost (σ : Bool) (v : Normal) (M : Cylinder) (hf : Controlled R (-3) U)
    (hw : Angular R (-3) W) :
    Controlled R (-3) (fun i => output σ v M (R.h i) (U i) (W i)) :=
  hf.add ((fixed hw.base _).add ((curvature_cost M hw).lower (by decide)))

end Corner.SlowTrial
