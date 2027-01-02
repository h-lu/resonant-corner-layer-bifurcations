module
public import Resonant.Curve.Circuit
public import Resonant.JetPull.Summed
public import Resonant.Reference.Result

@[expose] public noncomputable section
namespace Corner.Curve
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {d : Data 2} {D : Set (E 2)} {T : Collar d}
  {x y w e : E 2} {f : Field 2} {g u : ℝ → E 2} {F : E 2 → E 2}
  {a b c r s t h ρ z : ℝ} {v : Normal}
variable {U V : Family 2} {W J : Coeff 2} {A : Set (E 2)}


def gate : ContDiffBump (0:ℝ) := ⟨1,3/2,one_pos,by norm_num⟩

lemma gate_spec : Cut gate 2 ∧ Function.Even (gate : Line) ∧
    ∀ s, 0 ≤ gate s ∧ gate s ≤ 1 ∧ (|s| ≤ 1 → gate s = 1) := by
  refine ⟨⟨two_pos,gate.contDiff,gate.eventuallyEq_one,?_⟩,gate.neg,fun s =>
    ⟨gate.nonneg,gate.le_one,fun hs => gate.one_of_mem_closedBall ?_⟩⟩
  · rw [gate.tsupport_eq]
    intro s hs
    rw [mem_closedBall,Real.dist_eq,sub_zero] at hs
    exact abs_lt.mp ((show |s| ≤ 3/2 from hs).trans_lt (by norm_num))
  rwa [mem_closedBall,Real.dist_eq,sub_zero]

def scale (d : Data 2) (g : ℝ → E 2) : Line := length d ∘ g

def build (d : Data 2) (g : ℝ → E 2) (ρ : ℝ) (U : Family 2) (W : Coeff 2) : Cylinder where
  toroidal := false
  ρ := ρ
  γ := g
  n := d.normal ∘ g
  a := scale d g
  potential := fun h z x => Corner.Z d U h (d.atR (g x) (h * scale d g x * z))
  first := fun z x => W 1 (g x) (scale d g x * z)
  cutoff := gate

namespace Circuit
variable (H : Circuit d D g ρ)
include H

lemma normal (hd : Geometry d) (hD : Label d D) :
    ContDiff ℝ ∞ (d.normal ∘ g) ∧ Function.Periodic (d.normal ∘ g) period :=
  ⟨contDiff_iff_contDiffAt.mpr fun s =>
    (Zoom.normal_inf hd (H.on hD s)).comp s H.smooth.contDiffAt,
    fun s => congrArg d.normal (H.periodic s)⟩

lemma amplitude (hd : Geometry d) (hD : Label d D) :
    ContDiff ℝ ∞ (scale d g) ∧ Function.Periodic (scale d g) period :=
  ⟨contDiff_iff_contDiffAt.mpr fun s =>
    (length_smooth hd (H.on hD s)).comp s H.smooth.contDiffAt,
    fun s => congrArg (length d) (H.periodic s)⟩

lemma panel (hd : Geometry d) (hD : Label d D) :
    JetPull.Panel d D (fun w => g w.1) (scale d g) :=
  ⟨H.smooth.comp contDiff_fst,⟨fun _ => H.periodic,fun _ _ => rfl⟩,
    fun w => H.range_eq ▸ mem_range_self w.1,(H.amplitude hd hD).1,(H.amplitude hd hD).2⟩

end Circuit

end Corner.Curve
