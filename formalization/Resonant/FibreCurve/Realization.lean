module
public import Resonant.FibreCurve.Smooth

@[expose] public noncomputable section
namespace Corner.FibreCurve
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Curve (Circuit scale gate gate_spec)
open Rotation (ray pole_norm section_eq)
variable {v : Normal} {d : Data 2} {D A : Set (E 2)} {r ρ h z x : ℝ}
  {j : ℕ} {g : ℝ → E 2} {U : Family (2+j)} {Y : Coeff (2+j)}
  {f : E 2 → ℝ} {a : E 2} {M : Cylinder}

theorem realizes (hv : Calibrated v) (hd : Geometry d) (hp : HalfSpace d)
    (hj : 1 ≤ j) (ha : Geometry (rotated d j r)) (hA : Label d A)
    (hu : Reference v (rotated d j r) (quotient 2 j ⁻¹' A) U)
    (hy : Expansion v (rotated d j r) (quotient 2 j ⁻¹' A) U Y)
    (hD : Label d D) (hi : D ⊆ A) (H : Circuit d D g ρ) (hf : ContDiff ℝ ∞ f) :
    AxialPlaneModel v d D (build d g ρ j r U Y f) := by
  obtain ⟨hs,hper⟩ := H.amplitude hd hD
  obtain ⟨ht,ht',hb⟩ := first hd hp hD H hy f
  have hm : ModelSmooth (build d g ρ j r U Y f) :=
    ⟨H.pos,Curve.period_pos,by
      intro w hw
      rcases hw with rfl|hw
      · exact ⟨H.smooth,H.periodic⟩
      rw [mem_singleton_iff] at hw
      rw [hw]
      exact H.normal hd hD,hs,hper,fun x =>
        ⟨Curve.length_pos hd (H.on hD _),H.speed hd hD x⟩,ht,ht',hb,
      gate_spec.1,gate_spec.2.1,gate_spec.2.2,potential hd hp hD H ha hu.1 hf Y⟩
  refine ⟨hm,rfl,H.inj,H.range_eq,fun _ => ⟨rfl,rfl⟩,2+j,rotated d j r,quotient 2 j ⁻¹' A,U,Y,
    foot j g,correction d f g,?_⟩
  refine ⟨hv,ha,Rotation.preimage_label hp hj hA r,hu,hy,hm,rfl,foot_smooth H j,
    fun x => congrArg (ray (Rotation.pole j)) (H.periodic x),?_,?_,fun _ _ => rfl,
    correction_band hd hD H hf,fun _ _ => rfl⟩
  · intro x
    rw [mem_preimage,foot_mem hp (H.on hD x).1]
    exact hi (H.range_eq ▸ Set.mem_range_self _)
  intro x
  have he := foot_mem hp (H.on hD x).1 j
  rw [Rotation.kappa hd hp (x := foot j g x) (he.symm ▸ (H.on hD x).1),he]
  rfl

theorem component (hv : Calibrated v) (hd : Geometry d) (hp : HalfSpace d)
    (hj : 1 ≤ j) (ha : Geometry (rotated d j r)) (hA : Label d A)
    (hu : Reference v (rotated d j r) (quotient 2 j ⁻¹' A) U)
    (hD : Label d D) (hc : IsConnected D) (hi : D ⊆ A) :
    ∃ M, AxialPlaneModel v d D M ∧
      Match d (FibreGauge.corrected j (OrbitJet.sectionValue 1 j U)) M := by
  obtain ⟨g,ρ,H⟩ := Curve.circuit hd hD hc
  obtain ⟨f,hf,he⟩ := extra_field hd hp j
  obtain ⟨Y,hy⟩ := hu.2.2.2.1
  exact ⟨_,realizes hv hd hp hj ha hA hu hy hD hi H hf,exact_tube hd hp hD H he r U Y⟩

end Corner.FibreCurve
