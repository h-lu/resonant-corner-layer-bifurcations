module
public import Resonant.DirectTransfer.Count

@[expose] public noncomputable section
namespace Corner.DirectTransfer
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open RayEnergy
open JetEnergy
variable {r₀ : ℕ} {𝓜 : Fin r₀ → Cylinder} {𝓔 : Fin k → Packet r₀} {ν₀ : Normal}
open Crossing Up
open StaticFrames Coverage
variable {D : Set (E N)} {P₀ : Feet N r₀} {α θ : ι → ℝ} {e₀ : ι → Fin k → Packet r₀} {b₀ : ι → Fin k → Field N} {S : ℝ}
open BandTransfer ReverseTransfer LogBounds
variable {l₀ : ι → Fin k → ℝ} {f₀ : ι → Fin k → Field N}
    {v₀ p₀ : ι → Fin k → X B} {ℓ : ι → ℝ}
    {F₀ : ι → Frame B m} {M₀ : ι → MatrixR m} {Ξ₀ : ι → Fin k → E m}

variable {flat : Bool}

lemma potential_jets (E : Setting β U c) (R : Regime ι) (n : ℕ) :
    Jets R false n (fun i => pot (R.h i ^ 3) (ref B U (R.h i))) := by
  have hp := (E.pot_path (R := R) (τ := fun _ => 0) tendsto_const_nhds 0 n).val
  apply hp.congr
  filter_upwards [E.regular R] with i ht
  simpa only [Mixed.timePot,timeH,Real.exp_zero,mul_one] using pot_eq ht

lemma density_jets (β : Weight B) (R : Regime ι) (n : ℕ) :
    Jets R false n (fun _ => β.density) := by
  have hi : Jets R false n (fun _ => β.inv) :=
    Jets.smooth (φ := fun x => (β.field x)⁻¹) R n
      (fun x hx => (β.smooth x hx).inv (β.pos x hx).ne')
  exact hi.mul hi

lemma shifted_jets (E : Setting β U c) (hl : Cost R false ℓ) (n : ℕ) :
    Jets R false n (fun i => pot (R.h i ^ 3) (ref B U (R.h i)) -
      ((R.h i ^ 2)⁻¹ * ℓ i) • β.density) :=
  (potential_jets E R n).sub ((density_jets β R n).smul ((E.scale R).inv.mul hl))

lemma elliptic (E : Setting β U c) (hl : Cost R false ℓ)
    (hv : Cost R flat (fun i => embed β (V i)))
    (hp : ∀ n, Jets R flat n Q)
    (he : ∀ᶠ i in R.l, Acts (R.h i) (ref B U (R.h i)) (V i)
      (β.density * (Q i + ℓ i • V i))) (n : ℕ) : Jets R flat n V := by
  let Z := fun i => pot (R.h i ^ 3) (ref B U (R.h i)) - ((R.h i ^ 2)⁻¹ * ℓ i) • β.density
  let Y := fun i => (R.h i ^ 2)⁻¹ • (β.density * Q i)
  have hy (n : ℕ) : Jets R flat n Y := by
    apply (((hp n).mul (density_jets β R n)).smul (E.scale R).inv).congr
    exact Eventually.of_forall fun i => congrArg ((R.h i ^ 2)⁻¹ • ·) (mul_comm _ _)
  have hh : ∀ᶠ i in R.l, Forced (Z i) (V i) (Y i) :=
    (R.pos.and he).mono fun _ hi => (forced_shift β hi.1).mpr hi.2
  induction n with
  | zero =>
    exact Forced.gain (shifted_jets E hl 0).value (hy 0).value (ordinary_cost β hv) hh
  | succ n ih =>
    have h1 : Jets R false n (fun _ => (1:X B)) :=
      Jets.smooth (φ := fun _ => (1:ℝ)) R n (fun _ _ => contDiffAt_const)
    apply ((ih.mul (h1.sub (shifted_jets E hl n))).add (hy n)).gain.congr
    filter_upwards [hh] with i hi
    rw [mul_comm (V i)]
    exact Eq.symm hi

end Corner.DirectTransfer
