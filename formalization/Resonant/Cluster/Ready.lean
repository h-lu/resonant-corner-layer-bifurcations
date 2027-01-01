module
public import Resonant.Cluster.Common
public import Resonant.Cluster.FlatTangent
public import Resonant.Cluster.ComplexChart
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Crossing Isolate Up
open LogBounds (ref)
variable {α : Line} {H : ℝ → System B k} {A₀ : ChartData B k} {O : Opens ℝ}
    {K : Set ℝ} {ζ : ComplexAmp k} {mode : Bool} {L L₀ d : ℝ}

def waveAt (H : ℝ → System B k) (r : ℝ) (p : ℝ × ComplexAmp k) :=
  (H p.1).wave r p.2
def correctAt (H : ℝ → System B k) (r : ℝ) (p : ℝ × ComplexAmp k) :=
  (H p.1).zC r p.2
def outputAt (H : ℝ → System B k) (r : ℝ) (p : ℝ × ComplexAmp k) :=
  (H p.1).GC r p.2

structure Ready (β : Weight B) (U : Family N) (c : Line) (ε : ℝ)
    (α : Line) (H : ℝ → System B k) (r a b t : ℝ) : Prop where
  time : α t ∈ Ioo 0 ε
  data : active β U c (α t) (H t)
  frame : ContDiffAt ℝ ∞ (fun u => (H u).frame) t
  block : ContDiffAt ℝ ∞ (fun u => (H u).block) t
  small : ∀ ζ, ‖ζ‖ ≤ 4*b → Admits β (H t) r a ζ
  wave : ∀ ζ, ‖ζ‖ ≤ 4*b → ContDiffAt ℝ ∞ (waveAt H r) (t,ζ)
  correction : ∀ ζ, ‖ζ‖ ≤ 4*b → ContDiffAt ℝ ∞ (correctAt H r) (t,ζ)
  output : ∀ ζ, ‖ζ‖ ≤ 4*b → ContDiffAt ℝ ∞ (outputAt H r) (t,ζ)

def cylinder (O : Opens ℝ) (b : ℝ) (k : ℕ) : Opens (ℝ × ComplexAmp k) :=
  ⟨(O : Set ℝ) ×ˢ ball 0 (4*b), O.isOpen.prod isOpen_ball⟩

lemma ready_band (hr : Interval B U ε) (hα : ContDiff ℝ ∞ α)
    (hh : ∀ t ∈ O, Ready β U c ε α H r a b t) :
    BandOn β U c ε O α H :=
  ⟨hr,hα.contDiffOn,fun _ h => (hh _ h).time,fun _ h => (hh _ h).data,
    fun _ h => (hh _ h).frame.contDiffWithinAt,fun _ h => (hh _ h).block.contDiffWithinAt⟩

lemma ready_wave (hr : Interval B U ε) (hα : ContDiff ℝ ∞ α)
    (hh : ∀ t ∈ O, Ready β U c ε α H r a b t) :
    WaveOn β U c ε (cylinder O b k) (α ∘ Prod.fst) (H ∘ Prod.fst) r Prod.snd := by
  have hc := ready_band hr hα hh
  have hm : MapsTo Prod.fst (cylinder O b k : Set (ℝ × ComplexAmp k)) O := fun _ h => h.1
  refine ⟨⟨hr,(hα.comp contDiff_fst).contDiffOn,hc.times.comp hm,fun _ h => hc.data _ (hm h),
    hc.frame.comp contDiffOn_fst hm,hc.block.comp contDiffOn_fst hm⟩,contDiffOn_snd,?_,?_,?_⟩
  · exact fun _ h => ((hh _ h.1).small _ (mem_ball_zero_iff.mp h.2).le).1
  · exact fun _ h => ((hh _ h.1).wave _ (mem_ball_zero_iff.mp h.2).le).contDiffWithinAt
  · exact fun _ h => ((hh _ h.1).output _ (mem_ball_zero_iff.mp h.2).le).contDiffWithinAt


end Corner.Cluster
