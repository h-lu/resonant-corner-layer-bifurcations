module
public import Resonant.Band.Rows

@[expose] public noncomputable section
namespace Corner.Band
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Strip Trial
variable {F G : Strip.Field} {I J₀ : Axis} {p₀ : Plane}
open Asymptotics FlatForm
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]


lemma expand (a k : ℝ) (u r : Row) (h : ℝ)
    (hu : ∀ i, k * u i = r i * wt h i) (i j : Axis) :
    outer (k^2 * a) u i j = outer a r i j * wt h i * wt h j := by
  rw [outer,outer]
  calc
    _ = a*(k*u i)*(k*u j) := by ring
    _ = _ := by rw [hu,hu]; ring

lemma expand_one (a : ℝ) (u : Row) (h : ℝ)
    (hu : u 2 = 0) (i j : Axis) :
    outer a u i j = outer a u i j * wt h i * wt h j := by
  have he : ∀ i, 1 * u i = u i * wt h i := by
    intro i
    fin_cases i <;> simp [wt,hu,show (⟨2,by decide⟩ : Fin 3) = 2 by rfl]
  simpa using expand a 1 u u h he i j

lemma angular (M : Cylinder) (q : Point) (i : Axis) :
    q.h * dX M q.h q.p i = nx M q i * wt q.h i := by
  fin_cases i <;> simp [dX,nx,wt]

lemma tangential (h : ℝ) (i : Axis) : h * tangent i = tangent i * wt h i := by
  fin_cases i <;> simp [tangent,wt]

lemma restore (hs : S.L.potential = v.lower) (M : Cylinder) (q : Point) (i j : Axis) :
    Strip.correction S M q.h i j q.p =
      switch M q.h q.p.1 * change v M q i j * wt q.h i * wt q.h j := by
  have hx : fX M q.h q.p = q.h^2 * xx M (loc q) := by
    rw [fX,xx,b_eq,c_eq,loc,← mul_pow]
    ring
  have hz : fZ M q.h q.p = zz M (loc q) := by rw [zz,b_eq]; rfl
  simp only [Strip.correction,mask,curved,flat,Pi.add_apply,hx,hz,linear,hs,mul_pow,
    change,main]
  conv_lhs => rw [expand _ _ _ _ _ (angular M q),expand _ _ _ _ _ (tangential q.h),
    expand_one _ (dZ M q.h q.p) q.h rfl,expand_one _ Strip.normal q.h rfl,
    expand_one (fV M q.h q.p) val q.h rfl,expand_one (2*v.lower q.p.1) val q.h rfl]
  ring


end Corner.Band
