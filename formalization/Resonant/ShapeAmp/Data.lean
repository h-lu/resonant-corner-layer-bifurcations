module
public import Resonant.ShapePulse.Mean
public import Resonant.TransportFlow.Normalize

@[expose] public noncomputable section
namespace Corner.ShapeAmp
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open ShapeODE (Profile Sector Growing Plane)
open ShapePulse (Light)
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ k : ℝ} {l m n j i : ℕ} {p q : Plane}
  {F G U V : Profile} {X Y : ℝ → Line} {m₀ m₁ : ℤ}
  {A B D W T : Plane → Wave} {d e : Plane → ℂ} {α β : ℂ} {f g w u : Wave}

def Scalar (I : Set ℝ) (d : Plane → ℂ) := ∀ k ∈ Sector I, ContDiffAt ℝ ∞ d k

namespace Scalar

lemma const (a : ℂ) : Scalar I (fun _ => a) := fun _ _ => contDiffAt_const

lemma add (hd : Scalar I d) (he : Scalar I e) : Scalar I (d+e) :=
  fun _ h => (hd _ h).add (he _ h)

lemma mul (hd : Scalar I d) (he : Scalar I e) : Scalar I (d*e) :=
  fun _ h => (hd _ h).mul (he _ h)

lemma neg (hd : Scalar I d) : Scalar I (-d) := fun _ h => (hd _ h).neg

lemma sub (hd : Scalar I d) (he : Scalar I e) : Scalar I (d-e) :=
  fun _ h => (hd _ h).sub (he _ h)

lemma inv (hd : Scalar I d) (h₀ : ∀ k ∈ Sector I, d k ≠ 0) : Scalar I d⁻¹ :=
  fun _ h => (hd _ h).inv (h₀ _ h)

lemma star (hd : Scalar I d) : Scalar I (fun k => conj (d k)) :=
  fun _ h => Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp _ (hd _ h)

lemma real (hd : Scalar I d) : Scalar I (fun k => ((d k).re : ℂ)) :=
  fun _ h => Complex.ofRealCLM.contDiff.contDiffAt.comp _
    (Complex.reCLM.contDiff.contDiffAt.comp _ (hd _ h))


lemma rho (I : Set ℝ) : Scalar I (fun p => (p.1:ℂ)) :=
  fun _ _ => Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_fst

lemma frequency (I : Set ℝ) : Scalar I (fun p => (p.2:ℂ)) :=
  fun _ _ => Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_snd

lemma avg (ho : IsOpen I) (hf : SmoothPeriodic I X) :
    Scalar I (fun p => (Corner.avg (X p.1):ℂ)) :=
  fun p hp => Complex.ofRealCLM.contDiff.contDiffAt.comp _
    ((ShapePulse.mean ho hf hp.1).comp p contDiffAt_fst)

lemma congr (hd : Scalar I d) (ho : IsOpen I) (he : EqOn e d (Sector I)) :
    Scalar I e := fun _ hp => (hd _ hp).congr_of_eventuallyEq
      (he.eventuallyEq_of_mem ((ShapeODE.opened ho).mem_nhds hp))

lemma sum {ι : Type} (s : Finset ι) {d : ι → Plane → ℂ} (hd : ∀ i ∈ s, Scalar I (d i)) :
    Scalar I (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact const 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hd i (by simp)).add (ih fun j hj => hd j (Finset.mem_insert_of_mem hj))

end Scalar

def field (F : Profile) (p : Plane) := Envelope.toWave (ShapePulse.fiber F p.1)

/-- The real profiles have uniform decay, and all momentum dependence is in smooth scalars. -/
inductive Amp (I : Set ℝ) : (Plane → Wave) → Prop where
  | wave {F : Profile} (hf : Light I F) : Amp I (field F)
  | add {A B : Plane → Wave} (ha : Amp I A) (hb : Amp I B) : Amp I (A+B)
  | scale {d : Plane → ℂ} {A : Plane → Wave} (hd : Scalar I d) (ha : Amp I A) :
      Amp I (fun p => d p • A p)
  | congr {A B : Plane → Wave} (ha : Amp I A) (he : EqOn B A (Sector I)) : Amp I B

namespace Amp

lemma rapid (ha : Amp I A) (hp : p ∈ Sector I) : rapidWave (A p) := by
  induction ha with
  | wave hf => exact (hf.slice hp.1).pulse.rapid
  | add _ _ h₁ h₂ => exact add_rapid h₁ h₂
  | scale _ _ h => exact smul_rapid h _
  | congr _ he h => rw [he hp]; exact h

lemma zero (I : Set ℝ) : Amp I 0 := by
  refine (wave (ShapePulse.Light.zero I)).congr ?_
  intro p _
  funext z x
  simp [field,Envelope.toWave,ShapePulse.fiber]

lemma neg (ha : Amp I A) : Amp I (-A) := by
  have he : -A = (fun p => (-1:ℂ) • A p) := by funext p; simp
  rw [he]
  exact scale (Scalar.const _) ha

lemma sub (ha : Amp I A) (hb : Amp I B) : Amp I (A-B) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

lemma sum {ι : Type} (s : Finset ι) {a : ι → Plane → Wave} (ha : ∀ i ∈ s, Amp I (a i)) :
    Amp I (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i (by simp)).add (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

lemma base (hv : Calibrated v) (I : Set ℝ) : Amp I (fun _ => Ripple.ground v) :=
  wave (ShapePulse.base hv I)
end Amp

end Corner.ShapeAmp
