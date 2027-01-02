module
public import Resonant.Cluster.Ready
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

structure TraceAt (β : Weight B) (a : ℝ) (A : ChartData B k) (t R : ℝ) : Prop where
  basis : RealBasisAt B A.sys A.basis t
  frame : ContDiffAt ℝ ∞ (fun u => (A.sys u).frame) t
  presented : A.Presented t R
  reg : ∀ ζ, ‖ζ‖ < R → ContDiffAt ℝ ∞ (correctAt A.sys A.scale) (t,ζ)
  narrow : ∀ ξ, ‖ξ‖ < R → Narrow β a ((A.sys t).wR A.scale ξ)

lemma trace_on (hr : Interval B U ε) (hα : ContDiff ℝ ∞ α) (hb : 0 < b)
    (hh : ∀ t ∈ O, Ready β U c ε α H r a b t) (hk : IsCompact K) (ho : K ⊆ O) :
    ∃ (e : ℝ → Fin k → Field N) (Z : ℝ → ComplexAmp k → E N → ℂ),
      ∀ t ∈ K, TraceAt β a (⟨H,r,e,Z⟩ : ChartData B k) t (3*b) := by
  obtain ⟨e,he⟩ := (ready_band hr hα hh).representative hk ho
  have hl : 3*b < 4*b := by linarith
  have hm : K ×ˢ closedBall (0:ComplexAmp k) (3*b) ⊆ cylinder O b k :=
    prod_mono ho (closedBall_subset_ball hl)
  obtain ⟨Z,hZ⟩ := (ready_wave hr hα hh).representative (hk.prod (isCompact_closedBall _ _)) hm
  refine ⟨e,Function.curry Z,fun t ht => ?_⟩
  have hu := hh t (ho ht)
  have hv (ζ : ComplexAmp k) (hζ : ‖ζ‖ < 3*b) := hZ (t,ζ) ⟨ht,mem_closedBall_zero_iff.mpr hζ.le⟩
  have hw (ξ : E k) (hξ : ‖ξ‖ < 3*b) := hu.small (realAmp ξ)
    (by rw [norm_realAmp]; exact (hξ.trans hl).le)
  exact ⟨he _ ht,hu.frame,
    ⟨fun _ h => hu.output _ (h.trans hl).le,fun _ h => (hu.small _ (h.trans hl).le).1,
      fun _ h => (hv _ h).full,fun _ h => (hv _ h).joint,
      fun _ h => ⟨(hw _ h).1,(hw _ h).2.1⟩⟩,
    fun _ h => hu.correction _ (h.trans hl).le,fun _ h => (hw _ h).2.2⟩

lemma TraceAt.chart (hT : TraceAt β a A₀ t b)
    (hS : AtSystem β U c h u p I T D a s (A₀.sys t)) :
    AtChart β U c h u p I T D a s A₀ t b := by
  have he : put T s = (A₀.sys t).frame := by rw [hS.eq]; rfl
  exact ⟨hS,⟨hT.basis.classical,fun i => by rw [he]; exact hT.basis.rep i⟩,hT.presented,
    hT.basis.joint,hT.narrow⟩


end Corner.Cluster
