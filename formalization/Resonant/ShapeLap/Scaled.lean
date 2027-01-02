module
public import Resonant.ShapeLap.Geometry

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

def sample (P : Revolution) (ρ : ℝ) (d : Data 3) (g : Placement) (f : Field 3)
    (h s x φ : ℝ) := f (d.atR (foot P ρ g x φ) (h*s))

lemma scaled (H : Realization P ρ d g) (s x φ : ℝ) :
    ∀ᶠ h in small, ∀ f : Field 3, ContDiffAt ℝ ∞ f (d.atR (foot P ρ g x φ) (h*s)) →
      let W := sample P ρ d g f h
      let B := factors P ρ x s
      h^2 * Lap f (d.atR (foot P ρ g x φ) (h*s)) =
        iteratedDeriv 2 (fun y => W y x φ) s +
        h * B.H h * deriv (fun y => W y x φ) s +
        h^2 * (B.X h * deriv (fun y => W s y φ) x +
          B.Y h * iteratedDeriv 2 (fun y => W s y φ) x +
          B.Z h * iteratedDeriv 2 (W s x) φ) := by
  have hl := ShapeMetric.lap H.family H.inside x s
  filter_upwards [near H x φ s,hl.filter_mono nhdsWithin_le_nhds] with h hm hL f hf
  let X := tube d (foot P ρ g)
  have ht : ContDiffAt ℝ ∞ (fun y => f (X (h*s,y,φ))) x :=
    (hf.comp (f := X) (h*s,x,φ) hm.smooth).comp (f := fun y => (h*s,y,φ)) x
      (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  have he := expand (M := base P ρ) rfl hm hf
  have hd := hL _ (deriv_regular ht)
  rw [hd] at he
  dsimp only [sample,factors]
  rw [show Lap f (d.atR (foot P ρ g x φ) (h*s)) = _ from he]
  have hr := congrFun (Control.scale_time h (fun t => f (X (t,x,φ))) 2) s
  have hh := congrFun (Control.scale_time h (fun t => f (X (t,x,φ))) 1) s
  simp only [smul_eq_mul,pow_one,iteratedDeriv_one] at hr hh
  dsimp only [X,tube] at hr hh ⊢
  rw [hr,hh]
  simp only [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ',iteratedDeriv_zero]
  unfold sample
  unfold ShapeMetric.curvature
  ring

end Corner.ShapeLap
