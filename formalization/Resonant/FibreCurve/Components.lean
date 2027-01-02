module
public import Resonant.FibreCurve.Chart
public import Resonant.TubeChart.Axial
public import Resonant.SmallRoot.Plane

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

open TubeChart
set_option linter.concreteInstances false

lemma sector (hv : Calibrated v) (hd : Geometry d) (hD : Label d D) (hi : D ⊆ A)
    (hm : AxialPlaneModel v d D M) {V : Family 2} (he : Match d V M) :
    AxialSector v d A V (fun x _ => M.γ x) M := by
  have hs : TubeChart.image (fun x _ => M.γ x) = D := by
    rw [← hm.2.2.2.1]
    ext z
    exact ⟨fun ⟨p,h⟩ => ⟨p.1,h⟩,fun ⟨x,h⟩ => ⟨(x,0),h⟩⟩
  refine ⟨TubeChart.axial_plane hd hD hm,hs.symm ▸ hD,hs.symm ▸ hi,?_,?_,
    Band.axial_plane hv hd hD hm,fun R => TubeJets.axial_plane hv hd hD hm R⟩
  · intro x _ t
    rw [← Rotation.heightL_apply,Data.atR,map_add,map_smul,smul_eq_mul,
      ← (hm.2.2.2.2.1 x).1]
    rfl
  intro K
  filter_upwards [he,self_mem_nhdsWithin] with h hh hp z hz x φ
  rw [hh z hz x,sub_self,abs_zero]
  exact Real.rpow_nonneg (le_of_lt hp) _

variable [warp : FibreGauge.Warp]

theorem models (hv : Calibrated v) (hd : Geometry d) (hp : HalfSpace d)
    (hj : 1 ≤ j) (ha : Geometry (rotated d j r)) (hA : Label d A)
    (hu : Reference v (rotated d j r) (quotient 2 j ⁻¹' A) U) :
    AxialData v d A (FibreGauge.corrected j (OrbitJet.sectionValue 1 j U)) := by
  obtain ⟨l,X,hX,hp',ht⟩ := SmallRoot.pieces hd hA
  have hi (i) : X i ⊆ A := ht.symm ▸ subset_iUnion X i
  choose M hm he using fun i => component hv hd hp hj ha hA hu (hX i).1 (hX i).2 (hi i)
  refine axial_data (P₀ := fun i x _ => (M i).γ x) (𝓜 := M) hv hd hA ?_
    (fun i => sector hv hd (hX i).1 (hi i) (hm i) (he i))
    (fun i => SmallRoot.axial_curve hv hd (hX i).1 (hm i))
  have hs (i) : Set.range (Function.uncurry (fun x (_ : ℝ) => (M i).γ x)) = X i := by
    rw [← (hm i).2.2.2.1]
    ext z
    exact ⟨fun ⟨p,h⟩ => ⟨p.1,h⟩,fun ⟨x,h⟩ => ⟨(x,0),h⟩⟩
  simpa only [Pieces,hs] using And.intro hX (And.intro hp' ht)

end Corner.FibreCurve
