module
public import Resonant.Locality.Regular

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


open Up Crossing

lemma sample_unit (B : Base N) (hm : Mode B.d h f b φ) :
    pair B (sample B φ) (sample B φ) = 1 := by
  have he := read_sample B (classical_cont hm.1)
  exact (pair_rep he he).trans hm.2.1

lemma sample_acts (B : Base N) (hh : 0 < h) (hu : ClassicalField B.d f) (hm : Mode B.d h f b φ) :
    Acts h (sample B f) (sample B φ) (b • sample B φ) := by
  have he := read_sample B (classical_cont hm.1)
  refine Acts.of_classical hh hm.1 (read_sample B (classical_cont hu)) he ?_
  intro x hx
  rw [hm.2.2 _ hx,ContinuousMap.smul_apply,smul_eq_mul,he x]

lemma sample_fixed (B : Base N) (hh : 0 < h) (hu : ClassicalField B.d f) (hm : Mode B.d h f b φ) :
    Fixed (pot (h^3) (sample B f)) (b/h^2) (sample B φ) :=
  (fixed_acts hh ..).mpr (sample_acts B hh hu hm)

lemma mode_rep (B : Base N) (hh : 0 < h) (hu : ClassicalField B.d f)
    (hr : ∃ g, Smooth B.d.closed g ∧ Same B.d f g) (hm : Mode B.d h f b φ) :
    ∃ ψ, Smooth B.d.closed ψ ∧ Same B.d φ ψ := by
  obtain ⟨g,hg,hfg⟩ := hr
  let m := sample B φ
  let I : Opens ℝ := ⊤
  have hf : sample B f = restricted B hg := by
    ext x
    rw [← read_sample B (classical_cont hu) x,hfg x.2]
    rfl
  have hc (n : ℕ) : Curve I B n (fun _ => m) := by
    induction n with
    | zero => exact contDiffOn_const
    | succ n ih =>
      have h₁ : Curve I B n (fun _ => (1 : X B)) :=
        curve_const B (f := fun _ => 1) (fun _ _ => contDiffAt_const) n I
      have h₂ : Curve I B n (fun _ => mean B) := curve_const B B.ok.mean_smooth n I
      have hp : Curve I B n (fun _ => 1 - pot (h^3) (sample B f)) := by
        rw [hf]
        exact h₁.sub (((curve_const B hg n I).sub h₂).smul contDiffOn_const)
      have hv := ((hp.mul ih).add (ih.smul (c := fun _ => b/h^2) contDiffOn_const)).S
      exact hv.congr fun _ _ => (sample_fixed B hh hu hm).symm
  obtain ⟨W,hW,h⟩ := represent_curve hc (show (0:ℝ) ∈ I from trivial)
  refine ⟨W 0,fun x hx => (h.self_of_nhds x hx).comp (f := fun y => (0,y)) x
    (contDiffAt_const.prodMk contDiffAt_id),fun x hx => ?_⟩
  exact (read_sample B (classical_cont hm.1) ⟨x,hx⟩).trans (hW.self_of_nhds ⟨x,hx⟩).symm

lemma same_smooth (hd : Geometry d) (hs : Smooth d.closed ψ) (he : Same d φ ψ) :
    Smooth d.Ω φ :=
  fun x hx => (hs x (subset_closure hx)).congr_of_eventuallyEq
    ((hd.isOpen.eventually_mem hx).mono fun _ hy => he (subset_closure hy))

end Corner.Locality
