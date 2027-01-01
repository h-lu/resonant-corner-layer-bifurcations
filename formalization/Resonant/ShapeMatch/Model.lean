module
public import Resonant.ShapeLap.Actual

@[expose] public noncomputable section
namespace Corner.ShapeMatch
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {Λ : Set (E 3)} {U : Family 3} {A : Coeff 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ}
open ShapePlace
open JetPull (Slot)
open ShapeLap
open ShapeTaylor (trunc trunc_at trunc_next trunc_zero)
variable {W V T : ℝ → Line} {u : Line} {p : Slot}

def approx (S : ℕ → ShapeODE.Profile) (j : ℕ) (ρ h s x : ℝ) :=
  trunc (j+1) S (ρ,x) s h

def predicted (P : Revolution) (ρ : ℝ) (S : ℕ → ShapeODE.Profile)
    (j : ℕ) (s x : ℝ) : ShapeLimit.State where
  w := fun h => approx S j ρ h s x
  r := fun h => deriv (fun t => approx S j ρ h t x) s
  rr := fun h => iteratedDeriv 2 (fun t => approx S j ρ h t x) s
  x := fun h => deriv (fun t => approx S j ρ h s t) x
  xx := fun h => iteratedDeriv 2 (fun t => approx S j ρ h s t) x
  φφ := fun _ => 0
  q := trunc (j+1) (qterm P) (ρ,x) s
  p := trunc (j+1) (pterm P) (ρ,x) s

lemma residual_eq (hf : TorusFamily P) (hr : ρ ∈ P.I) (hs : Profiles v P S)
    (j : ℕ) (s x : ℝ) :
    defect (factors P ρ x s) (predicted P ρ S j s x) =
      ShapeDefect.error P S (j+1) (j+1) (ρ,x) s := by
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
  simp only [approx,he,ht.line_eq hp s h 2,ht.angle_eq hr,ShapeDefect.error,ShapeDefect.parallel,
    Pi.sub_apply,Pi.mul_apply,Pi.add_apply,ShapeTaylor.radialPath,mul_zero,add_zero,sq]

lemma model (hf : TorusFamily P) (hr : ρ ∈ P.I) (hs : Profiles v P S)
    (j : ℕ) (s x : ℝ) :
    let F := predicted P ρ S j s x
    ContDiffAt ℝ ∞ (defect (factors P ρ x s) F) 0 ∧
    iteratedDeriv j (defect (factors P ρ x s) F) 0 = 0 ∧
    Tendsto F.w small (𝓝 (ShapeODE.lead v P (ρ,x) s)) ∧ Bounded F.q := by
  have hp : (ρ,x) ∈ ShapeODE.Sector P.I := ⟨hr,trivial⟩
  have ht : Prefix P.I (j+1) S := fun i _ => hs.data i
  dsimp only
  rw [residual_eq hf hr hs]
  refine ⟨(error_order hf ht (j+1)).reg _ hp s,?_,?_,
    ShapeLimit.continuous ((q_order hf (j+1)).reg _ hp s)⟩
  · rw [← (agree hf ht hr x s).iteratedDeriv_eq]
    exact hs.exact_jet ρ hr j x s
  have hh := ((ht.order hf.1).reg _ hp s).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  rw [trunc_zero,hs.zero] at hh
  exact hh

end Corner.ShapeMatch
