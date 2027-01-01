module
public import Resonant.OrbitJet.Flat

@[expose] public noncomputable section
namespace Corner.OrbitJet
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}
open Rotation (ray dir)
variable {g : E (k+1+j) ≃ₗᵢ[ℝ] E (k+1+j)}
    {U Y : Family (k+1+j)} {u u' : Field (k+1+j)}
    {A : Data n} {f l : Field n} {a₀ b₀ : E n} {F : Set (E (k+1+j))}
variable {K : ℝ} {W : Coeff (k+1+j)}

lemma reverse (hg : Rotary.Action (k := k) (j := j) g) :
    Rotary.Action (k := k) (j := j) g.symm := by
  intro x
  rw [← hg (g.symm x),g.apply_symm_apply]

lemma action (hd : Geometry d) (hp : HalfSpace d) (D : Set (E (k+1))) (r : ℝ)
    (hg : Rotary.Action (k := k) (j := j) g) :
    Action (rotated d j r) (quotient (k+1) j ⁻¹' D) g := by
  refine ⟨fun _ => hg.closed hp,fun x => by rw [mem_preimage,mem_preimage,hg x],
    fun x => congrArg d.p (hg x),fun x => congrArg d.q (hg x),?_⟩
  intro u hu x hx y hy
  have hb : g x ∈ frontier (rotated d j r).Ω := by
    rw [Rotation.boundary hd hp,mem_preimage,hg x]
    rwa [Rotation.boundary hd hp] at hx
  obtain ⟨z,hz⟩ := hd.domain.2.2.2 _ (show quotient (k+1) j (g x) ∈ frontier d.Ω by
    rwa [Rotation.boundary hd hp] at hb)
  have ho := Rotation.outward (hp _ (frontier_subset_closure
    (show quotient (k+1) j (g x) ∈ frontier d.Ω by rwa [Rotation.boundary hd hp] at hb))) hz r
  apply Rotation.same_zero (Rotary.outward_map hg r ho) hy
  rw [← inner_gradient_left,Rotary.gradient_map,g.symm.inner_map_map,inner_gradient_left]
  exact hu _ hb _ ho

lemma fibre (hv : Calibrated v) (hd : Geometry d) (hp : HalfSpace d) (hj : 1 ≤ j)
    (ha : Geometry (rotated d j r)) (hD : Label d D)
    (hu : Reference v (rotated d j r) (quotient (k+1) j ⁻¹' D) U) (K : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ (rotated d j r).closed, ∀ y,
      quotient (k+1) j x = quotient (k+1) j y → |U h x - U h y| ≤ h^K := by
  filter_upwards [flat hv ha (Rotation.preimage_label hp hj hD _) hu K] with h ht x hx y he
  obtain ⟨g,hg,rfl⟩ := Rotary.transitive he
  exact ht g (action hd hp D r hg) (action hd hp D r (reverse hg)) _ hx

lemma intrinsic (hv : Calibrated v) (hd : Geometry d) (hp : HalfSpace d) (hj : 1 ≤ j)
    (ha : Geometry (rotated d j r)) (hD : Label d D)
    (hu : Reference v (rotated d j r) (quotient (k+1) j ⁻¹' D) U)
    (hw : Expansion v (rotated d j r) (quotient (k+1) j ⁻¹' D) U W)
    (hx : x ∈ (rotated d j r).surface) (he : quotient (k+1) j x = quotient (k+1) j y) (n : ℕ) :
    W n x = W n y := by
  obtain ⟨g,hg,rfl⟩ := Rotary.transitive he
  exact (action hd hp D r hg).coefficients hv ha (Rotation.preimage_label hp hj hD _) hu hw n x hx

end Corner.OrbitJet
