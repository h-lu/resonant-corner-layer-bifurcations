module
public import Resonant.ShapeLap.Scaled

@[expose] public noncomputable section
namespace Corner.ShapeLap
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
variable {X : Slot → E 3} {F G : Slot → ℝ} {p : Slot} {f : Field 3}

def values (P : Revolution) (ρ : ℝ) (d : Data 3) (g : Placement) (U : Family 3)
    (h : ℝ) := sample P ρ d g (Locality.stateAt d U h) h

def actual (P : Revolution) (ρ : ℝ) (d : Data 3) (g : Placement) (U : Family 3)
    (s x φ : ℝ) : ShapeLimit.State where
  w := fun h => values P ρ d g U h s x φ
  r := fun h => deriv (fun t => values P ρ d g U h t x φ) s
  rr := fun h => iteratedDeriv 2 (fun t => values P ρ d g U h t x φ) s
  x := fun h => deriv (fun t => values P ρ d g U h s t φ) x
  xx := fun h => iteratedDeriv 2 (fun t => values P ρ d g U h s t φ) x
  φφ := fun h => iteratedDeriv 2 (values P ρ d g U h s x) φ
  q := fun h => ShapePlace.read d.q d P ρ g x φ (h*s) / h
  p := fun h => ShapePlace.read (Lap d.p) d P ρ g x φ (h*s)

lemma state (H : Realization P ρ d g) (hu : Reference v d Λ U) (s x φ : ℝ) :
    ∀ᶠ h in small, d.atR (foot P ρ g x φ) (h*s) ∈ d.closed ∧ Smooth d.closed (U h) ∧
      ContDiffAt ℝ ∞ (Locality.stateAt d U h) (d.atR (foot P ρ g x φ) (h*s)) := by
  have hs := Locality.near_surface H.geom (H.surface x φ) (tendsto_id : Tendsto id small small)
    (tendsto_const_nhds (x := s • d.normal (foot P ρ g x φ)))
  filter_upwards [hs,Zoom.smoothN hu.1] with h hh hv
  have hm : d.atR (foot P ρ g x φ) (h*s) ∈ d.closed := by
    simpa only [Data.atR,id_eq,mul_smul] using hh
  exact ⟨hm,hv.2,((hv.2 _ hm).sub (H.geom.mean_smooth _ hm)).div_const _⟩

theorem flat (H : Realization P ρ d g) (hu : Reference v d Λ U) (s x φ : ℝ) (j : ℕ) :
    Limit j (defect (factors P ρ x s) (actual P ρ d g U s x φ)) 0 := by
  have hs := Locality.flat_error H.geom (H.surface x φ) hu (tendsto_id : Tendsto id small small)
    (tendsto_const_nhds (x := s • d.normal (foot P ρ g x φ))) j
  apply Tendsto.congr' _ hs
  filter_upwards [state H hu s x φ,scaled H s x φ,eventually_mem_nhdsWithin]
    with h ⟨hm,hv,hc⟩ hl hh
  have hL := hl _ hc
  have he := (Locality.state_equation H.geom (show 0 < h from hh) hm hv).2
  rw [hL] at he
  dsimp only [id_eq]
  rw [← mul_smul]
  congr 1
  dsimp only [defect,actual,values,ShapePlace.read]
  rw [div_pow]
  unfold sample Data.atR at he ⊢
  linear_combination he

end Corner.ShapeLap
