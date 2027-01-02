module
public import Resonant.Plumb.Equation
public import Resonant.Reference.Weights

@[expose] public noncomputable section
namespace Corner.Plumb
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
open Gauge Lens OuterPath Weave FirstTrace
variable {q : ι → ℝ} {U : ι → X → ℝ} {B : ι → X → ℝ} {V : ι → Y → ℝ}
variable {N : ℕ} {M : Setup N} {b : ι → Probe M} {L A : ℝ}
    {p : Probe M} {u : Piece N} {v : Normal} {P : Product M v}
    {d : Data N} {y : E N} {s r t h : ℝ} {c : Sample.Path N} {R : Set (E N)}
variable {φ ψ : Line} {T : Refs N} {σ : ℝ}


/-- Value and first mean derivative at the centre of a probe. -/
structure Simple (φ : Line) (C : ℝ) : Prop where
  val : |φ 0| ≤ C
  diff : DifferentiableAt ℝ φ 0
  der : |deriv φ 0| ≤ C

namespace Simple
lemma mono (h : Simple φ C) (he : C ≤ D) : Simple φ D :=
  ⟨h.val.trans he,h.diff,h.der.trans he⟩
lemma congr (h : Simple φ C) (he : ψ =ᶠ[𝓝 0] φ) : Simple ψ C :=
  ⟨by rw [he.eq_of_nhds]; exact h.val,h.diff.congr_of_eventuallyEq he,
    by rw [he.deriv_eq]; exact h.der⟩
lemma const (r : ℝ) : Simple (fun _ => r) |r| :=
  ⟨le_rfl,differentiableAt_const _,by simp⟩
lemma add (h : Simple φ C) (g : Simple ψ D) : Simple (φ+ψ) (C+D) :=
  ⟨(abs_add_le ..).trans (add_le_add h.val g.val),h.diff.add g.diff,by
    rw [(h.diff.hasDerivAt.add g.diff.hasDerivAt).deriv]
    exact (abs_add_le ..).trans (add_le_add h.der g.der)⟩
lemma sub (h : Simple φ C) (g : Simple ψ D) : Simple (φ-ψ) (C+D) :=
  ⟨(abs_sub ..).trans (add_le_add h.val g.val),h.diff.sub g.diff,by
    rw [(h.diff.hasDerivAt.sub g.diff.hasDerivAt).deriv]
    exact (abs_sub ..).trans (add_le_add h.der g.der)⟩
lemma scalar (h : Simple φ C) (r : ℝ) : Simple (fun z => r*φ z) (|r| * C) := by
  refine ⟨?_,h.diff.const_mul _,?_⟩
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h.val (abs_nonneg _)
  rw [(h.diff.hasDerivAt.const_mul r).deriv,abs_mul]
  exact mul_le_mul_of_nonneg_left h.der (abs_nonneg _)
end Simple

def lineAt (p : Probe M) (u : Piece N) : Line :=
  fun t => u (p.c.run (p.t+t)) p.D p.h p.x

lemma simple_bound (hu : Cost b L A u) :
    ∃ C > 0, ∀ i, Simple (lineAt (b i) u) (C*(b i).h^A) := by
  let F := fun t : ℝ => ((0:ℝ),t,(0:E N))
  have hf : Tame (fun _ : ι => (0:ℝ)) (fun _ => F) :=
    at_zero (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  have hh : Weighted (fun i => (b i).h^A) (fun _ : ι => (0:ℝ))
      (fun i => lineAt (b i) u) := by
    refine (Weighted.comp (a := fun _ => 0) (F := fun _ => F)
      (G := fun i => (b i).view L u) hu hf).congr fun i => .of_forall fun t => ?_
    simp [F,lineAt,Probe.view,Probe.move,Probe.read,Probe.motion]
  obtain ⟨C,hC,hc⟩ := hh.value
  obtain ⟨D,hD,hd⟩ := (hh.eval 1).value
  refine ⟨max C D,by positivity,fun i => ?_⟩
  have hp := ((b i).pow A).le
  refine ⟨?_,(hh.smooth i).differentiableAt (by simp),?_⟩
  · rw [← Real.norm_eq_abs]; exact (hc i).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp)
  rw [← Real.norm_eq_abs]
  exact (hd i).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hp)

end Corner.Plumb
