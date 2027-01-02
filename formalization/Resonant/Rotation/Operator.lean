module
public import Resonant.Rotation.Jacobi
public import Resonant.Outside.Correction

@[expose] public noncomputable section
namespace Corner.Rotation
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}

def weighted (j : ℕ) (p : Field (k+1)) (a : E (k+1)) :=
  Lap p a + (j:ℝ) / tau a * fderiv ℝ p a (EuclideanSpace.single (Fin.last k) 1)

lemma weighted_three (j : ℕ) (p : Field 3) : weighted j p = WeightedLap j p := rfl

theorem lap (hx : 0 < tau (quotient (k+1) j x)) (hp : ContDiffAt ℝ 2 p (quotient (k+1) j x)) :
    Lap (p ∘ quotient (k+1) j) x = weighted j p (quotient (k+1) j x) := by
  have hq : ContDiffAt ℝ 2 (quotient (k+1) j) x := (smooth hx).of_le (by simp)
  rw [lap_trace (hp.comp x hq),jacobi hx hp,trace (proj_ray hx),weighted,
    lap_trace hp,slope,last_coord (gradient _ _),← Physical.fderiv_standard,Physical.standard]
  push_cast
  ring

lemma radial_deriv (hx : 0 < tau (quotient (k+1) j x))
    (hp : DifferentiableAt ℝ p (quotient (k+1) j x)) (a : E (k+1)) :
    fderiv ℝ (p ∘ quotient (k+1) j) x (ray (dir (k := k) (j := j) x) a) =
      fderiv ℝ p (quotient (k+1) j x) a := by
  rw [fderiv_comp _ hp (diff hx),ContinuousLinearMap.comp_apply,proj_ray hx]

lemma same_zero {n : ℕ} {d : Data n} {u : Field n} {z e w : E n}
    (he : Outward d.Ω z e) (hw : Outward d.Ω z w)
    (hz : fderiv ℝ u z e = 0) : fderiv ℝ u z w = 0 := by
  obtain ⟨g,hg,hz',hn,hq,rfl⟩ := he
  apply Outside.normal_eq (hg.differentiableAt (by simp)) hz' hn hq hw
  rw [map_smul,smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hn))

theorem neumann (hd : Geometry d) (hp : HalfSpace d) (r : ℝ) (j : ℕ)
    (hu : ∀ a ∈ d.closed, ContDiffAt ℝ 2 p a) :
    Neumann (rotated d j r) (p ∘ quotient (k+1) j) ↔ Neumann d p := by
  constructor
  · intro hf a ha b hb
    have hc : a ∈ d.closed := frontier_subset_closure ha
    have hx := section_eq (pole_norm j) (hp _ hc).le
    have hg := hp _ hc
    have hu' := (hu _ hc).differentiableAt (by decide)
    rw [← hx] at hg hu' hb
    have he := hf _ (by rwa [boundary hd hp,mem_preimage,hx]) _ (outward hg hb r)
    rwa [radial_deriv hg hu',hx] at he
  intro hf x hx y hy
  rw [boundary hd hp,mem_preimage] at hx
  obtain ⟨b,hb⟩ := hd.domain.2.2.2 _ hx
  have hc := frontier_subset_closure hx
  have ht := hp _ hc
  exact same_zero (outward ht hb r) hy ((radial_deriv ht
    ((hu _ hc).differentiableAt (by decide)) _).trans (hf _ hx b hb))

end Corner.Rotation
