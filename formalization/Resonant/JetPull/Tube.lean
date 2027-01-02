module
public import Resonant.JetPull.Window
public import Resonant.Shared.Coefficients

@[expose] public noncomputable section
namespace Corner.JetPull
open Set Filter Topology Metric MeasureTheory TopologicalSpace Away Mixed Isolate
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 430000
variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x y : X} {f : X → Y} {R : Regime ι} {a w : ι → X} {F : ι → X → Y} {G : ι → Y → Z}
  {n k : ℕ} {b : Bool} {M r h : ℝ}
open Physical Folds Crossing Outside
variable {N : ℕ} {d e : Data N} {B : Base N} {v : Normal} {D S T : Set (E N)}
  {U V : Family N} {σ : ι → ℝ} {ξ : ι → E N}
variable {A : Line} {g : ℝ × ℝ → E N}
variable {p : ι → Space} {u : ι → Slot}


def chart (d : Data N) (g : Angles → E N) (A : Line) (h : ℝ) (q : Slot) :=
  d.atR (g q.2) (offset A h q)

def physical (d : Data N) (g : Angles → E N) (A : Line) (R : Regime ι) :=
  fun i (w : Space) => (w.1,chart d g A (timeH (R.h i) w.1) w.2)

def field (d : Data N) (U : Family N) (g : Angles → E N) (A : Line) (R : Regime ι) :=
  fun i (w : Space) => timed d U R i (physical d g A R i w)

structure Panel (d : Data N) (D : Set (E N)) (g : Angles → E N) (A : Line) : Prop where
  smooth : ContDiff ℝ ∞ g
  per : Repeat g
  mem : ∀ q, g q ∈ D
  scale : ContDiff ℝ ∞ A
  cyc : Function.Periodic A period

namespace Window
variable (H : Window R p)
include H

lemma vertical (n : ℕ) : Path R p false n (fun _ q => q.2.1) := by
  apply Run.pre ((ContinuousLinearMap.fst ℝ ℝ Angles).comp (ContinuousLinearMap.snd ℝ ℝ Slot))
    (f := fun _ x => x)
  apply identity
  apply Cost.of_le (Rate.power R (-1))
  filter_upwards [H.bound,R.pos,((Trial.widths 1).comp R.down).eventually
    (Iic_mem_nhds zero_lt_one)] with i hi hp hw
  change |(p i).2.1| ≤ R.h i ^ (-1:ℝ)
  rw [Real.rpow_neg hp.le,Real.rpow_one,← one_div,le_div_iff₀ hp,mul_comm]
  change R.h i * Trial.width (R.h i)^1 ≤ 1 at hw
  rw [pow_one] at hw
  exact (mul_le_mul_of_nonneg_left hi hp.le).trans hw

lemma clock (n : ℕ) : Path R p false n (fun i q => timeH (R.h i) q.1) :=
  Run.pre (ContinuousLinearMap.fst ℝ ℝ Slot) (f := fun i => timeH (R.h i))
    (Run.clock H.zero n)

lemma time (n : ℕ) : Path R p false n (fun _ q => q.1) := by
  apply Run.pre (ContinuousLinearMap.fst ℝ ℝ Slot) (f := fun _ x => x)
  apply identity
  exact Cost.of_le (Rate.const R (a := 1) zero_le_one)
    (H.zero.norm.eventually (Iic_mem_nhds (by simp)))

lemma interior (hd : Geometry d) (hD : Label d D) (P : Panel d D g A) :
    ∀ᶠ i in R.l, chart d g A (timeH (R.h i) (p i).1) (p i).2 ∈ d.closed := by
  obtain ⟨C⟩ := collar hd
  have ht : Tendsto (fun i => Real.sqrt (timeH (R.h i) (p i).1)) R.l (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (H.down.mono_right nhdsWithin_le_nhds).sqrt
  filter_upwards [H.short P.scale P.cyc,ht.eventually (Iio_mem_nhds hd.tube.1)] with i hi hh
  exact subset_closure (C.interior hd (hD.1 (P.mem _)) (hi.trans_lt hh))

end Window

end Corner.JetPull
