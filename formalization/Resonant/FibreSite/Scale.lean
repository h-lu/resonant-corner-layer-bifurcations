module
public import Resonant.FibreSite.Project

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

open ShapeLap (sample germ)

def factors (L : FibreJet.Drift P) (ρ x s : ℝ) : ShapeLimit.Coefficients where
  H := fun h => L.H (ρ,x) (h*s)
  X := fun h => L.X (ρ,x) (h*s)
  Y := fun h => ShapeMetric.second P (ρ,x) (h*s)
  Z := fun h => ((base P ρ).b (h*s) x ^ 2)⁻¹

lemma valid (hf : TorusFamily P) (hr : ρ ∈ P.I) (L : FibreJet.Drift P) (x s : ℝ) :
    Valid (factors L ρ x s) := by
  obtain ⟨_,_,hY,hZ⟩ := ShapeLap.valid hf hr x s
  exact ⟨ShapeLimit.continuous (germ hf hr x s L.regH),
    ShapeLimit.continuous (germ hf hr x s L.regX),hY,hZ⟩

lemma scaled (H : Site P ρ l d) (s x φ : ℝ) :
    ∀ᶠ h in small, ∀ f : Field 3, ContDiffAt ℝ ∞ f (d.atR (foot P ρ place x φ) (h*s)) →
      let W := sample P ρ d place f h
      let B := factors (FibreJet.law H.family H.positive l) ρ x s
      h^2 * Rotation.weighted l f (d.atR (foot P ρ place x φ) (h*s)) =
        iteratedDeriv 2 (fun y => W y x φ) s +
        h * B.H h * deriv (fun y => W y x φ) s +
        h^2 * (B.X h * deriv (fun y => W s y φ) x +
          B.Y h * iteratedDeriv 2 (fun y => W s y φ) x +
          B.Z h * iteratedDeriv 2 (W s x) φ) := by
  filter_upwards [ShapeLap.near H.chart x φ s,ShapeLap.scaled H.chart s x φ] with h hm he f hf
  have hd := vertical (r := h*s) (x := x) (φ := φ) H hm hf
  have hb := he f hf
  have hc := congrFun (Control.scale_time h (fun t => f (chartMap P ρ d (t,x,φ))) 1) s
  simp only [smul_eq_mul,pow_one,iteratedDeriv_one] at hc
  have ht : tau (d.atR (foot P ρ place x φ) (h*s)) = FibreShape.height P (ρ,x) (h*s) :=
    (Rotation.heightL_apply (chartMap P ρ d (h*s,x,φ))).symm.trans (H.height (h*s,x,φ))
  dsimp only [factors,FibreJet.law,FibreJet.rate,Pi.add_apply,Pi.div_apply,Pi.mul_apply]
  rw [Rotation.weighted,mul_add,ht]
  dsimp only [chartMap,tube] at hd hc
  dsimp only [ShapeLap.factors,sample] at hb
  dsimp only [sample]
  erw [hd,hb,hc]
  ring!

end Corner.FibreSite
