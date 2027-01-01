module
public import Resonant.Mixed.Time
public import Resonant.LogBounds.Trace

@[expose] public noncomputable section
namespace Corner.Mixed
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Away
variable {ι Y Z W V : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : Regime ι} {τ : ι → Y} {n m k : ℕ} {b : Bool}
    {f g : ι → Y → Z} {P : (ι → Z) → Prop} {Q : (ι → W) → Prop}

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {N : ℕ} {B : Base N} {U : Family N} {D : Set (E N)} {v : Normal}
    {u w : ι → Y → X B} {σ : ι → ℝ} {I : ι → ℕ} {L A₀ ε : ℝ}

lemma zero_jets (B : Base N) (R : Regime ι) (b : Bool) (k : ℕ) :
    Jets R b k (fun _ => (0 : X B)) := by
  obtain ⟨A,_,_,_,T,hT⟩ := Up.models B k
  exact (jet_model hT).mpr ⟨_,Cost.zero R b,Eventually.of_forall fun _ => map_zero T⟩

instance : Law R (Jets (B := B) R b k) :=
  ⟨fun h => h.congr,zero_jets ..,fun h => h.add,fun h => h.sub,fun h => h.smul⟩

abbrev Fields (R : Regime ι) (τ : ι → Y) (b : Bool) (n k : ℕ) (f : ι → Y → X B) :=
  Run R τ (Jets R b k) n f

namespace Run
lemma timesField (h : Fields R τ b n k u) (g : Fields R τ false n k w) :
    Fields R τ b n k (fun i x => u i x * w i x) :=
  h.bilin g (ContinuousLinearMap.mul ℝ (X B)) fun ha hb => ha.mul hb

lemma sqField (h : Fields R τ false n k u) :
    Fields R τ false n k (fun i x => (u i x)^2) := by
  simp only [sq]
  exact h.timesField h

lemma gain (h : Fields R τ b n k u) :
    Fields R τ b n (k+1) (fun i x => S B (u i x)) :=
  h.post (fun _ => S B) fun hu => hu.gain

lemma lower (h : Fields R τ b n k u) : Fields R τ false n k u :=
  h.change fun hu => hu.bounded

lemma base (h : Fields R τ b n k u) : Path R τ b n u :=
  h.change fun hu => hu.value

lemma spatial (h : Path R τ b n u) : Fields R τ b n 0 u :=
  h.change fun hu => hu

lemma smooth (R : Regime ι) (τ : ι → Y) (B : Base N) (n k : ℕ)
    {φ : Field N} (hs : Smooth B.d.closed φ) :
    Fields R τ false n k (fun _ _ => restricted B hs) :=
  fixed (Jets.smooth R k hs)
end Run

def timeRef (B : Base N) (U : Family N) (R : Regime ι) :=
  fun i t => LogBounds.ref B U (timeH (R.h i) t)

def timeErr (B : Base N) (U : Family N) (R : Regime ι) :=
  fun i t => err B U (timeH (R.h i) t)

theorem flat_error (hs : SmoothN B.d U) (hr : ResidualFlat B.d U)
    (ht : Tendsto σ R.l (𝓝 0)) (n k : ℕ) : Fields R σ true n k (timeErr B U R) := by
  obtain ⟨ε,he,hg⟩ := interval B hs
  apply Run.via_levels _ (fun j _ => LogBounds.residual_jets hs hr ht j k)
  filter_upwards [(time_down ht).eventually (Ioo_mem_nhdsGT he)] with i hi
  exact (err_smooth hg hi).comp _ (time_smooth _).contDiffAt

lemma time_ref (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
    (ht : Tendsto σ R.l (𝓝 0)) (n : ℕ) : Path R σ false n (timeRef B U R) := by
  obtain ⟨ε,he,hg⟩ := interval B hu.1
  apply Run.via_levels _ (fun j _ => LogBounds.ref_cost hv hl hu ht j)
  filter_upwards [(time_down ht).eventually (Ioo_mem_nhdsGT he)] with i hi
  exact (LogBounds.ref_repr hg hi).smooth.comp _ (time_smooth _).contDiffAt
end Corner.Mixed
