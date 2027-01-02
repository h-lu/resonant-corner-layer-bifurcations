module
public import Resonant.Cluster.Panels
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
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {O : Opens Y} {K : Set Y} {α : Y → ℝ} {H : Y → System B k}
    {A₀ : Y → Frame B k} {f₀ g₀ : Y → X B} {ξ₀ : Y → E k} {ζ₀ : Y → ComplexAmp k}

namespace BandOn
variable (C : BandOn β U c ε O α H)
include C

lemma forcing (n : ℕ) : Panel O B n (fun y => (H y).error) := by
  let I : Opens ℝ := ⟨Ioo 0 ε,isOpen_Ioo⟩
  have hI : Curve I B n (RankOne.err B U) :=
    trace_curve (F := residual B.d U) (fun _ ht => RankOne.res_real (C.reg _ ht))
      (fun _ ht _ hx => RankOne.residual_joint (C.reg _ ht) hx) n
  apply (hI.pullPanel C.clock C.times).congr
  intro y hy
  obtain ⟨_,_,_,_,_,ha⟩ := C.data y hy
  change (H y).error = _
  rw [ha.eq]
  rfl

lemma coeff (n : ℕ) : Panel O B n (fun y => 1 - potential B U (α y)) := by
  let I : Opens ℝ := ⟨Ioo 0 ε,isOpen_Ioo⟩
  have hI : Curve I B n (fun h => 1-potential B U h) := by
    apply trace_curve (F := fun t x => 1 - scalarPot B.d U t x)
    · intro t ht x
      exact congrArg (fun r : ℝ => 1-r) ((C.reg t ht).eval x)
    exact fun _ ht _ hx => contDiffAt_const.sub
      (((potential_rep C.reg ht).self_of_nhds ⟨_,hx⟩).1)
  exact hI.pullPanel C.clock C.times

lemma rise_panel (hf : Panel O B n f₀) (hg : Panel O B n g₀)
    (he : ∀ y ∈ O, Acts (α y) (ref B U (α y)) (f₀ y) (g₀ y)) :
    Panel O B (n+1) f₀ := by
  have hi : ContDiffOn ℝ ∞ (fun y => (α y ^ 2)⁻¹) (O : Set Y) :=
    (C.clock.pow 2).inv (fun _ hy => pow_ne_zero _ (C.times hy).1.ne')
  apply (((C.coeff n).mul hf).add (hg.smul hi)).S.congr
  intro y hy
  have ht := C.reg _ (C.times hy)
  have hx : Forced (potential B U (α y)) (f₀ y) ((α y ^ 2)⁻¹ • g₀ y) := by
    rw [← pot_eq ht,acts_iff ht.pos,smul_inv_smul₀ (pow_ne_zero 2 ht.pos.ne')]
    exact he y hy
  exact hx.symm

lemma columns (n : ℕ) (l : Fin k) :
    Panel O B n (fun y => (H y).frame (axis l)) := by
  induction n generalizing l with
  | zero => exact C.frame.clm_apply contDiffOn_const
  | succ n ih =>
    have hv := frame_panel (A₀ := fun y => (H y).frame) ih
      (C.block.clm_apply (contDiffOn_const (c := axis l)))
    apply C.rise_panel (ih l) ((density_panel O β n).mul hv)
    intro y hy
    obtain ⟨_,_,_,_,_,ha⟩ := C.data y hy
    exact ha.invariant _
end BandOn


end Corner.Cluster
