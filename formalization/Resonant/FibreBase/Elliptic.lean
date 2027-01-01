module
public import Resonant.FibreBase.Confine

@[expose] public noncomputable section
namespace Corner.FibreBase
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m j : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u V₀ w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k} {β : Weight B}
open FibreAction Away LogBounds OrbitJet
variable {ι : Type} {R : Regime ι} {V : Family N} {v : Normal}
  {D : Set (E N)} {δ : Data (k+1)} {Γ : Set (E (k+1))}
  {Y : Family (k+1+j)} {R₀ : Regime ℝ} {ℓ : ι → ℝ} {L K : ℝ}
  {G : Symmetries B} {F : ι → Field N} {W : ι → X B}
open Isolate Locality
open DirectTransfer (embed density_jets constant_rate)
open FibreVolume (norming area)

variable {flat : Bool} {Q : ι → X B}

lemma shifted_jets (E : Prepared G U R) (hl : Cost R false ℓ) (n : ℕ) :
    Away.Jets R false n (fun i => pot (R.h i ^ 3) (ref B U (R.h i)) -
      ((R.h i ^ 2)⁻¹ * ℓ i) • β.density) :=
  (E.potential n).sub ((density_jets β R n).smul ((invPow R 2).mul hl))

lemma elliptic (E : Prepared G U R) (hl : Cost R false ℓ)
    (hv : Cost R flat (fun i => embed β (W i)))
    (hp : ∀ n, Away.Jets R flat n Q)
    (he : ∀ᶠ i in R.l, Acts (R.h i) (ref B U (R.h i)) (W i)
      (β.density * (Q i + ℓ i • W i))) (n : ℕ) : Away.Jets R flat n W := by
  let Z := fun i => pot (R.h i ^ 3) (ref B U (R.h i)) - ((R.h i ^ 2)⁻¹ * ℓ i) • β.density
  let Y := fun i => (R.h i ^ 2)⁻¹ • (β.density * Q i)
  have hy (n : ℕ) : Away.Jets R flat n Y := by
    apply (((hp n).mul (density_jets β R n)).smul (invPow R 2)).congr
    exact Eventually.of_forall fun i => congrArg ((R.h i ^ 2)⁻¹ • ·) (mul_comm _ _)
  have hh : ∀ᶠ i in R.l, Forced (Z i) (W i) (Y i) :=
    (R.pos.and he).mono fun _ hi => (forced_shift β hi.1).mpr hi.2
  induction n with
  | zero =>
    exact Forced.gain (shifted_jets E hl 0).value (hy 0).value (Cluster.ordinary_cost β hv) hh
  | succ n ih =>
    have h1 : Away.Jets R false n (fun _ => (1:X B)) :=
      Jets.smooth (φ := fun _ => (1:ℝ)) R n (fun _ _ => contDiffAt_const)
    apply ((ih.mul (h1.sub (shifted_jets E hl n))).add (hy n)).gain.congr
    filter_upwards [hh] with i hi
    rw [mul_comm (W i)]
    exact Eq.symm hi

end Corner.FibreBase
