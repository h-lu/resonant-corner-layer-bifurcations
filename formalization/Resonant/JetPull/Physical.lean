module
public import Resonant.JetPull.Chain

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

def timed (d : Data N) (U : Family N) (R : Regime ι) :=
  fun i (p : ℝ × E N) => Corner.Z d U (timeH (R.h i) p.1) p.2

lemma Z_regular {y : E N} (hd : Geometry d) (hh : 0 < h) (hy : y ∈ d.closed)
    (hs : ContDiffAt ℝ ∞ (Function.uncurry U) (h,y)) :
    ContDiffAt ℝ ∞ (Function.uncurry (Corner.Z d U)) (h,y) := by
  have hp := (hd.mean_smooth _ hy).comp (f := Prod.snd) (h,y) contDiffAt_snd
  exact (contDiffAt_const.mul (hs.sub hp)).div contDiffAt_fst hh.ne'

lemma timed_path (hv : Calibrated v) (hd : Label B.d D) (hu : Reference v B.d D U)
    (ht : Tendsto σ R.l (𝓝 0)) (hx : ∀ᶠ i in R.l, ξ i ∈ B.d.closed) (n : ℕ) :
    Path R (fun i => (σ i,ξ i)) false n (timed B.d U R) := by
  obtain ⟨ε,he,hs⟩ := interval B hu.1
  let J := fun i => timeH (R.h i) ⁻¹' Ioo 0 ε
  apply (coeff_jets hv hd hu ht n n).joint (S := J) le_rfl
  · filter_upwards [(time_down ht).eventually (Ioo_mem_nhdsGT he),hx] with i hi hx
    exact ⟨(isOpen_Ioo.preimage (time_smooth _).continuous).uniqueDiffOn,hi,hx⟩
  refine Eventually.of_forall fun i t ht => ?_
  have ha := hs _ ht
  have hp := (potential_smooth hs ht).comp t (time_smooth _).contDiffAt
  refine ⟨((time_smooth _).pow 2).contDiffAt.smul hp,fun x hx => ⟨?_,coeff_real ha ⟨x,hx⟩⟩⟩
  have hz := Z_regular B.ok ha.pos hx (ha.smooth x hx)
  exact hz.comp (f := fun p : ℝ × E N => (timeH (R.h i) p.1,p.2)) (t,x)
    (((time_smooth _).contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)

end Corner.JetPull
