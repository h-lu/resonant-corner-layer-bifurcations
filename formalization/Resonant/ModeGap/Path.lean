module
public import Resonant.ModeGap.Avoid

@[expose] public noncomputable section
namespace Corner.ModeGap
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
open ModeRate
open Quartic (Gap)
variable {G : ι → Wave}
open ModeLocal
open ModeRate renaming Flat → Negligible

open ModeShell
variable {m₀ : ι → ℕ} {κ μ ξ : ℝ}

structure Track (R : Regime ι) (v : Normal) (M : Cylinder) (N m₀ : ι → ℕ) (s : ℝ) : Prop where
  interval : s ∈ Icc (0:ℝ) 1
  first : Tendsto (fun i => (meridianK M (R.h i) (N i))^2) R.l (𝓝 (v.a*s))
  second : Tendsto (fun i => (R.h i * m₀ i)^2) R.l (𝓝 (v.a*(1-s)))
  large : Large R N
  gap₀ : Gaps R v M 0
  gap₂ : Gaps R v M (doubled m₀)

lemma Track.ratio (D : Track R v M N m₀ s) (ha : 0 < v.a) :
    Tendsto (fun i => (meridianK M (R.h i) (N i))^2/v.a) R.l (𝓝 s) := by
  simpa only [mul_div_cancel_left₀ _ ha.ne'] using D.first.div_const v.a

lemma Track.bound (D : Track R v M N m₀ s) : BoundedK R M N :=
  ⟨|v.a*s|+1,by positivity,D.first.eventually
    (Iic_mem_nhds ((le_abs_self _).trans_lt (lt_add_one _)))⟩

lemma zero_limit (R : Regime ι) (v : Normal) (M : Cylinder) : ScaleLimit R v M 0 0 0 := by
  simpa [ScaleLimit,energyAt] using (tendsto_const_nhds (x := (0:ℝ)) (f := R.l))

lemma Track.first_limit (D : Track R v M N m₀ s) :
    ScaleLimit R v M 0 (twice N) (4*s) := by
  have he := D.first.const_mul 4
  rw [show 4*(v.a*s) = v.a*(4*s) by ring] at he
  refine he.congr (fun i => ?_)
  simp only [twice,energyAt,meridianK,Pi.zero_apply]
  push_cast
  ring

lemma Track.second_limit (D : Track R v M N m₀ s) :
    ScaleLimit R v M (doubled m₀) 0 (4-4*s) := by
  have he := D.second.const_mul 4
  rw [show 4*(v.a*(1-s)) = v.a*(4-4*s) by ring] at he
  refine he.congr (fun i => ?_)
  simp only [doubled,energyAt,Pi.zero_apply]
  push_cast
  ring

lemma Track.both_limit (D : Track R v M N m₀ s) :
    ScaleLimit R v M (doubled m₀) (twice N) 4 := by
  have he := (D.first.add D.second).const_mul 4
  rw [show 4*(v.a*s+v.a*(1-s)) = v.a*4 by ring] at he
  refine he.congr (fun i => ?_)
  simp only [doubled,twice,energyAt,meridianK]
  push_cast
  ring

lemma Track.first_guard (D : Track R v M N m₀ s) (E : Estimates v S M) :
    ∃ r b, Guard R S M 0 N (twice N) r b := by
  by_cases h : 4*s = 1
  · have hl := D.first_limit
    rw [h] at hl
    exact ⟨_,_,hl.pole E D.first (mul_pos E.cal.a_pos (by linarith))⟩
  obtain ⟨r,b,ho⟩ := D.first_limit.two E D.bound h
  exact ⟨r,b,ho.guard⟩

end Corner.ModeGap
