module
public import Resonant.ModeRate.Dual

@[expose] public noncomputable section
namespace Corner.ModeRate
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Rungs (symbol weight_nn weight_sum mass_sum)
open Rayleigh (energy)
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b c r s h C t D A B ε γ δ η ρ : ℝ} {i j n m k l : ℕ} {σ τ : Bool}
  {u w y x : graph S.A} {p q : Meridian.Index} {I K I₁ I₂ : Set Meridian.Index}
  {f g e : Wave} {α β : ℂ} {z : ℤ} {T : Op S}
open ModeCut
open ModePrimitive (shift Far Apart loss loss_nn)
open SlowEnergy (Thin price price_nn angle)
open SlowSup (Angular Controlled Estimates)
open CubicDecay (Bounded Slow)
open Away (Regime Cost Rate)
variable {f₁ g₁ f₂ g₂ : Wave} {ι : Type} {R : Regime ι} {U V W : ι → Wave}
  {N P : ι → ℕ} {Z₀ Z₁ : ι → ℤ} {X₁ X₂ X₃ : ι → ℝ} {d d₁ d₂ : ℤ}
  {Y Y₁ Y₂ : ι → graph S.A} {I₀ K₀ : ι → Set Meridian.Index}
open ModeSource (spin)
open SlowSup renaming Bound → Budget
open SlowEnergy renaming root → tenth
variable {A₀ A₁ : ι → ℂ} {F₀ F₁ : ι → graph S.A → ℂ}

def Centered (R : Regime ι) (Z : ι → ℤ) (U : ι → Wave) :=
  ∃ V, Slow R V ∧ ∀ᶠ i in R.l, U i = spin (Z i) (V i)

def source (S : Scale) (U : ι → Wave) (i : ι) (w : graph S.A) := ⟪J S.A w,rep (U i)⟫_ℂ

lemma Centered.conjugate (hu : Centered R Z₀ U) :
    Centered R (fun i => -Z₀ i) (fun i => star (U i)) := by
  obtain ⟨V,hV,he⟩ := hu
  refine ⟨_,hV.conjugate,?_⟩
  filter_upwards [he] with i hi
  rw [hi,ModeSource.spin_star]

lemma Centered.control (hu : Centered R Z₀ U) : Controlled R 0 U := by
  obtain ⟨V,hV,he⟩ := hu
  refine ⟨?_,(SlowDemod.bounded hV.base).norm.congr ?_⟩
  · filter_upwards [he,hV.rapid] with i hi hj
    rw [hi]
    exact ModeSource.spin_rapid hj _
  filter_upwards [he] with i hi
  rw [hi,ModeSource.spin_norm]

lemma source_cost (hf : Controlled R d U) (I : ι → Set Meridian.Index) (S : Scale) (M : Cylinder) :
    OnBand R S M d I (source S U) := by
  refine ⟨_,hf.norm.scale sqrt_period_pos.le,?_⟩
  filter_upwards [hf.rapid] with i hi w _
  refine (norm_inner_le_norm _ _).trans ?_
  rw [ModeSource.rep_norm hi,mul_comm]
  exact mul_le_mul_of_nonneg_left (mass_le ..)
    (mul_nonneg sqrt_period_pos.le (Quartic.wave_nonneg _))

lemma Centered.outside (hu : Centered R Z₀ U) (H : Large R N) (ha : 0 < a)
    (hs : ∀ᶠ i in R.l, Far (I₀ i) (Z₀ i) (a*N i)) (S : Scale) (M : Cylinder) (d : ℤ) :
    OnBand R S M d I₀ (source S U) := by
  obtain ⟨V,hV,he⟩ := hu
  let k := d.toNat
  have hb := (SlowDemod.bounded (hV k)).norm
  have hc := (H.shifted ha k).mul (Budget.const R sqrt_period_pos.le)
  refine ⟨_,hc.mul' hb (d := d) (by unfold k; omega),?_⟩
  filter_upwards [hV.rapid,he,hs,H.pos] with i hi hj hk hl w hw
  rw [source,hj]
  exact ModeSource.outside hw hk (mul_pos ha hl) hi M (R.h i) k

end Corner.ModeRate
