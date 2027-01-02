module
public import Resonant.Harmonics.Scalar

@[expose] public noncomputable section
namespace Corner.Harmonics
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Envelope Falloff
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g w u : Wave} {v : Normal} {M : Cylinder}
  {i j n m : ℕ} {k h a t z x b C : ℝ} {l : ℤ} {A B D : ℝ → Wave}
  {d e : ℝ → ℂ} {α β : ℂ} {r : Line}


inductive Amplitude : (ℝ → Wave) → Prop where
  | wave {F : ℝ → Line} (hf : Light F) : Amplitude (fun _ => toWave F)
  | add {A B : ℝ → Wave} (ha : Amplitude A) (hb : Amplitude B) : Amplitude (A+B)
  | scale {d : ℝ → ℂ} {A : ℝ → Wave} (hd : Scalar d) (ha : Amplitude A) :
      Amplitude (fun k => d k • A k)

namespace Amplitude

lemma rapid (ha : Amplitude A) (k : ℝ) : rapidWave (A k) := by
  induction ha with
  | wave hf => exact hf.pulse.rapid
  | add _ _ h₁ h₂ => exact add_rapid h₁ h₂
  | scale _ _ h => exact smul_rapid h _

lemma neg (ha : Amplitude A) : Amplitude (-A) := by
  have he : -A = (fun k => (-1:ℂ) • A k) := by funext k; simp
  rw [he]
  exact scale (Scalar.const _) ha

lemma sub (ha : Amplitude A) (hb : Amplitude B) : Amplitude (A-B) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

lemma zero : Amplitude 0 := by
  have h₁ : Pulse 0 := by
    refine ⟨fun l => ?_,fun _ => rfl⟩
    exact fun _ _ => NormalODE.Symbol.zero _ _ _
  have h₂ : Light 0 := ⟨h₁,fun _ _ => ⟨1,one_pos,fun x z => by simp [le_of_lt (Real.exp_pos _)]⟩⟩
  rw [show (0 : ℝ → Wave) = (fun _ => toWave 0) by funext k z x; simp [toWave]]
  exact wave h₂

lemma sum {ι : Type*} (s : Finset ι) {a : ι → ℝ → Wave} (ha : ∀ i ∈ s, Amplitude (a i)) :
    Amplitude (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i (by simp)).add (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

lemma finite {ι : Type} (ha : Amplitude A) {p : ι → ℝ}
    (h₀ : 0 < a) (hp : ∀ y, p y ∈ Icc a b) : Ripple.FiniteWaves (fun y => A (p y)) := by
  induction ha with
  | wave h => exact .fixed h.pulse.rapid
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | scale hd _ h =>
    obtain ⟨C,hC,hb⟩ := hd.bounded (b := b) h₀
    exact .scale ⟨C,hC,fun y => hb _ (hp y)⟩ h

lemma base (hv : Calibrated v) : Amplitude (fun _ => Ripple.ground v) :=
  wave (Falloff.ground hv)

end Amplitude


end Corner.Harmonics
