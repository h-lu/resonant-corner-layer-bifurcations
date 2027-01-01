module
public import Resonant.Rotation.Preimage
public import Resonant.Outside.Collar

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

lemma outward (hx : 0 < tau (quotient (k+1) j x))
    (ha : Outward d.Ω (quotient (k+1) j x) a) (r : ℝ) :
    Outward (rotated d j r).Ω x (ray (dir (k := k) (j := j) x) a) := by
  obtain ⟨q,hq,he,hg,hm,rfl⟩ := ha
  have hu := grad hx (hq.differentiableAt (by simp))
  have hw := ray_norm (dir_norm hx) (gradient q (quotient (k+1) j x))
  refine ⟨q ∘ quotient (k+1) j,hq.comp x (smooth hx),he,?_,
    ((continuous k j).tendsto x).eventually hm,?_⟩
  · rw [← norm_ne_zero_iff,hu,hw]
    exact norm_ne_zero_iff.mpr hg
  rw [hu,hw,map_smul]

lemma domain (hd : Geometry d) (hp : HalfSpace d) (hj : 1 ≤ j) (r : ℝ) :
    Domain (rotated d j r).Ω := by
  refine ⟨openSet hd j r,(compact hp Subset.rfl hd.compact j).isBounded.subset
    (preimage_mono subset_closure),connected hp subset_closure hd.connected hj,?_⟩
  rw [boundary hd hp]
  intro x hx
  obtain ⟨a,ha⟩ := hd.domain.2.2.2 _ hx
  exact ⟨_,outward (hp _ (frontier_subset_closure hx)) ha r⟩

lemma smooth_field (hp : HalfSpace d) (hq : Smooth d.closed q) (j : ℕ) (r : ℝ) :
    Smooth (rotated d j r).closed (q ∘ quotient (k+1) j) := by
  rw [closed hp]
  exact fun x hx => (hq _ hx).comp x (smooth (hp _ hx))

lemma kappa (hd : Geometry d) (hp : HalfSpace d)
    (hx : quotient (k+1) j x ∈ d.closed) (r : ℝ) :
    (rotated d j r).κ x = d.κ (quotient (k+1) j x) := by
  change ‖gradient (d.q ∘ quotient (k+1) j) x‖ = _
  rw [grad (hp _ hx) ((hd.gap_smooth _ hx).differentiableAt (by simp)),ray_norm (dir_norm (hp _ hx))]
  rfl

lemma normal (hd : Geometry d) (hp : HalfSpace d)
    (hx : quotient (k+1) j x ∈ d.closed) (r : ℝ) :
    (rotated d j r).normal x = ray (dir (k := k) (j := j) x) (d.normal (quotient (k+1) j x)) := by
  rw [Data.normal,kappa hd hp hx,Data.normal,map_smul]
  exact congrArg ((d.κ (quotient (k+1) j x))⁻¹ • ·)
    (grad (hp _ hx) ((hd.gap_smooth _ hx).differentiableAt (by simp)))

lemma atR (hd : Geometry d) (hp : HalfSpace d) (he : ‖e‖ = 1)
    (ha : a ∈ d.closed) (r t : ℝ) :
    (rotated d j r).atR (ray e a) t = ray e (d.atR a t) := by
  have hs := section_eq he (hp a ha).le
  have hx : quotient (k+1) j (ray e a) ∈ d.closed := hs.symm ▸ ha
  rw [Data.atR,normal hd hp hx,hs,fixed he (hp _ ha),Data.atR,map_add,map_smul]

end Corner.Rotation
