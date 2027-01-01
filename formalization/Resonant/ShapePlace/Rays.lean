module
public import Resonant.ShapePlace.Parameter

@[expose] public noncomputable section
namespace Corner.ShapePlace
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {D : Set (E 3)} {U : Family 3} {A : Coeff 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ}

def read (f : Field 3) (d : Data 3) (P : Revolution) (ρ : ℝ)
    (g : Placement) (x φ : ℝ) (r : ℝ) := f (d.atR (foot P ρ g x φ) r)

namespace Realization
variable (H : Realization P ρ d g)
include H

lemma read_jets (i : ℕ) (x φ : ℝ) :
    iteratedDeriv i (read d.q d P ρ g x φ) 0 = ShapeAngle.pull P (P.qjet i) ρ x ∧
    iteratedDeriv i (read (Lap d.p) d P ρ g x φ) 0 = ShapeAngle.pull P (P.pjet i) ρ x := by
  unfold read
  simp_rw [H.ray]
  exact H.agree i _ _

lemma tube_smooth : ContDiff ℝ ∞ (tube d (foot P ρ g)) := by
  rw [H.tube_eq]
  exact sweep_smooth H.rev.toProfile _

lemma smooth : ContDiff ℝ ∞ (Function.uncurry (foot P ρ g)) := by
  have hs := H.tube_smooth.comp (f := fun x : JetPull.Angles => ((0:ℝ),x))
    (contDiff_const.prodMk contDiff_id)
  simpa [Function.comp_def,tube,Data.atR,Function.uncurry] using! hs

lemma meridian (φ : ℝ) : ShapeTrace.Curve d (fun x => foot P ρ g x φ) :=
  ⟨H.smooth.comp (f := fun x => (x,φ)) (contDiff_id.prodMk contDiff_const),fun _ => H.surface _ _⟩

lemma circle (x : ℝ) : ShapeTrace.Curve d (foot P ρ g x) :=
  ⟨H.smooth.comp (f := fun t => (x,t)) (contDiff_const.prodMk contDiff_id),H.surface _⟩

lemma panel : JetPull.Panel d (torus P ρ g) (Function.uncurry (foot P ρ g)) (radius P ρ) :=
  ⟨H.smooth,H.rev.periodic g,fun _ => H.mem _ _,H.rev.sm,H.rev.per⟩

lemma regular {f : Field 3} (x φ : ℝ) (hf : Smooth d.closed f) :
    ContDiffAt ℝ ∞ (read f d P ρ g x φ) 0 := by
  have hh : ContDiff ℝ ∞ (fun r => d.atR (foot P ρ g x φ) r) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hm : d.atR (foot P ρ g x φ) 0 ∈ d.closed := by
    simpa [Data.atR] using (show foot P ρ g x φ ∈ d.closed from (H.surface x φ).1)
  exact (hf _ hm).comp 0 hh.contDiffAt

lemma eq_lower (hD : Label d D) (hl : torus P ρ g ⊆ D) (v : Normal) (x φ : ℝ) :
    W₀ v d D (foot P ρ g x φ) = ShapeODE.lead v P (ρ,x) := by
  rw [Zoom.W_value H.geom hD (H.surface x φ),ite_eq_left (hl (H.mem x φ)),H.gap]
  have h := positive_radius H.family H.inside x
  have ha : (1/radius P ρ x ^ 3)^(1/3:ℝ) = (radius P ρ x)⁻¹ := by
    rw [one_div,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul h.le]
    norm_num
  obtain ⟨_,he,_⟩ := Zoom.root_laws (show 0 < 1/radius P ρ x ^ 3 by positivity)
  rw [← he,ha]
  rfl

end Realization

end Corner.ShapePlace
