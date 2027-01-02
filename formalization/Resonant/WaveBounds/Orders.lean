module
public import Resonant.WaveBounds.Sums

@[expose] public noncomputable section
namespace Corner.WaveBounds
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away GraphBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {σ : Bool} {α β : ℂ}
  {f g u w e d : Wave} {s r : List Letter} {D : Letter}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave} {X : ι → ℂ} {N : ι → ℕ}
variable {q : Point v M S L ψ c C}
open Ripple Harmonics
variable {Z Y : Window v M → Wave} {B : ℝ → Wave} {p : Window v M}
variable {Y₀ : ℕ → ι → Wave}


/-- First fix the truncation order, then take the small parameter limit. -/
def orders (R : Regime ι) : Regime (ℕ × ι) where
  l := (atTop : Filter ℕ).curry R.l
  h p := R.h p.2
  down := tendsto_def.mpr fun _ hs => eventually_curry_iff.mpr
    (Eventually.of_forall fun _ => R.down hs)

lemma eventually_orders {P : ℕ × ι → Prop} :
    (∀ᶠ p in (orders R).l, P p) ↔ ∀ᶠ j in atTop, ∀ᶠ i in R.l, P (j,i) := Iff.rfl

lemma Tame.raise (hf : Tame R F) :
    Tame (orders R) (fun p => F p.2) := by
  refine ⟨fun p => hf.rapid p.2,fun s => ?_⟩
  obtain ⟨B,hB,a,h⟩ := hf.growth s
  exact ⟨B,hB,a,eventually_orders.mpr (Eventually.of_forall fun _ => h)⟩

lemma uniform_tame (R : Regime ι) (hr : ∀ j i, rapidWave (Y₀ j i))
    (hf : ∀ j, UniformWords (Y₀ j)) :
    Tame (orders R) (fun p => Y₀ p.1 p.2) := by
  refine ⟨fun p => hr p.1 p.2,fun s => ⟨1,one_pos,-1,?_⟩⟩
  apply eventually_orders.mpr
  refine Eventually.of_forall fun j => ?_
  obtain ⟨C,_,hC⟩ := hf j s
  have ht : Tendsto (fun i => C * R.h i) R.l (𝓝 0) := by simpa using R.zero.const_mul C
  filter_upwards [R.pos,ht.eventually (Iic_mem_nhds zero_lt_one)] with i hp hi
  refine ⟨Quartic.wave_nonneg _,(hC i).trans ?_⟩
  change C ≤ 1 * R.h i ^ (-1:ℝ)
  rw [one_mul,Real.rpow_neg hp.le,Real.rpow_one,← one_div,le_div_iff₀ hp]
  exact hi

def residual (A : RaySeries.Terms) (p : ℕ × Point v M S L ψ c C) :=
  actual p.2 - trunc A (p.1+2) p.2

lemma residual_tame (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : PlaneModel v d₁ D₁ M) (H : WaveGram.Approximation v M S L ψ c C A) :
    Tame (orders (regime v M S L ψ c C)) (residual A) :=
  (actual_tame hv hd hD hm H.ready).raise.sub
    (uniform_tame _ (Y₀ := fun j => trunc A (j+2))
      (fun j => trunc_rapid H (j+2)) (fun j => trunc_bound hv hm.1 H (j+2)))


end Corner.WaveBounds
