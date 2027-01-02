module
public import Resonant.FibreSite.Actual

@[expose] public noncomputable section
namespace Corner.FibreSite
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit ShapePlace
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {D : Set (E 3)} {V : Family 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ} {A : Coeff (3+l)} {U : Family (3+l)}
    {L : FibreJet.Drift P}
open JetPull (Slot)
variable {X : Slot → E 3} {F G : Slot → ℝ} {p : Slot} {f : Field 3}
open ShapeLap (sample values)
open ShapeMatch (approx predicted)
open ShapeTaylor (trunc trunc_at trunc_next trunc_zero)
open Rotation (ray section_eq)
open OrbitJet (sectionValue)
variable {R : ℝ}

lemma residual_eq (hf : TorusFamily P) (hr : ρ ∈ P.I) (hs : FibreJet.Profiles v L S)
    (j : ℕ) (s x : ℝ) :
    defect (factors L ρ x s) (predicted P ρ S j s x) =
      FibreJet.error L S (j+1) (j+1) (ρ,x) s := by
  have hp : (ρ,x) ∈ ShapeODE.Sector P.I := ⟨hr,trivial⟩
  have ht : Prefix P.I (j+1) S := fun i _ => hs.data i
  funext h
  have he := ht.line_eq hp s h 1
  rw [iteratedDeriv_one] at he
  have hx : iteratedDeriv 2 (fun t => approx S j ρ h s t) x =
      trunc (j+1) (dxs (dxs S)) (ρ,x) s h := by
    unfold approx
    rw [iteratedDeriv_succ',iteratedDeriv_one,ht.angle_eq hr,(ht.dx hf.1).angle_eq hr]
  dsimp only [defect,predicted,factors]
  rw [hx]
  simp only [approx,he,ht.line_eq hp s h 2,ht.angle_eq hr,FibreJet.error,FibreJet.parallel,
    Pi.sub_apply,Pi.mul_apply,Pi.add_apply,ShapeTaylor.radialPath,mul_zero,add_zero,sq]

lemma model (hf : TorusFamily P) (hr : ρ ∈ P.I) (hs : FibreJet.Profiles v L S)
    (j : ℕ) (s x : ℝ) :
    let F := predicted P ρ S j s x
    ContDiffAt ℝ ∞ (defect (factors L ρ x s) F) 0 ∧
    iteratedDeriv j (defect (factors L ρ x s) F) 0 = 0 ∧
    Tendsto F.w small (𝓝 (ShapeODE.lead v P (ρ,x) s)) ∧ Bounded F.q := by
  have hp : (ρ,x) ∈ ShapeODE.Sector P.I := ⟨hr,trivial⟩
  have ht : Prefix P.I (j+1) S := fun i _ => hs.data i
  dsimp only
  rw [residual_eq hf hr hs]
  refine ⟨(FibreJet.error_order (L := L) hf ht (j+1)).reg _ hp s,?_,?_,
    ShapeLimit.continuous ((q_order hf (j+1)).reg _ hp s)⟩
  · exact hs.exact_jet j _ hp s
  have hh := ((ht.order hf.1).reg _ hp s).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  rw [trunc_zero,hs.zero] at hh
  exact hh

end Corner.FibreSite
