module
public import Resonant.FrameMatch.Spatial

@[expose] public noncomputable section
namespace Corner.FrameMatch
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
open BandTransfer ReverseTransfer LogBounds DirectTransfer
variable {l₀ : ι → Fin k → ℝ} {f₀ : ι → Fin k → Field N}
    {v₀ p₀ : ι → Fin k → X B} {ℓ : ι → ℝ}
    {F₀ : ι → Frame B m} {M₀ : ι → MatrixR m} {Ξ₀ : ι → Fin k → E m}
variable {d x' : Fin k → E k} {d₀ x₀ : ι → Fin k → E k} {l : Fin k → ℝ}
variable {g₀ : ι → Fin k → Field N}

structure Linear (R : Regime ι) (v : Normal) (D : Set (E N)) (U : Family N)
    (P₀ : Feet N r₀) (M : Fin r₀ → Cylinder) (β : Weight B) (I : ι → Set ℝ)
    (f : ι → Fin k → Field N) (e : ι → Fin k → Packet r₀) (g : ι → Fin k → Field N) : Prop where
  physical : ∀ᶠ i in R.l, StaticFrames.Ready β U (density N) (R.h i) (I i) (f i)
  model : ∀ᶠ i in R.l, MFrame v M (R.h i) (I i) (e i)
  lift : ∀ᶠ i in R.l, ∀ j, CutoffLift B.d D P₀ M (R.h i) (e i j) (g i j)
  spatial : ∀ j n, Spatial R true B.d n (fun i => g i j - f i j)
  entries : ∀ j q, Cost R true (fun i =>
    FieldEnergy.entry B.d U β.field (density N) (R.h i) (f i) j q -
      packetForm v M (R.h i) (e i j) (e i q))

theorem linear (E : Setting β U (density N))
    (H : Data β U ν₀ D P₀ 𝓜 R S₀ l₀ v₀ T₀ D₀ x₀ e₀ f₀ g₀)
    (hd : Fixed R l₀ v₀ T₀ D₀ d₀) :
    Linear R ν₀ D U P₀ 𝓜 β S₀ f₀ (fun i => rotate (e₀ i) (d₀ i) (x₀ i))
      (fun i => onFrame (g₀ i) (d₀ i) (x₀ i)) :=
  ⟨H.mono fun _ hi => hi.physical,(H.and hd.ortho).mono fun _ h =>
    h.1.basis.rotate h.1.system.some h.2 h.1.coords.ortho,
    H.mono fun _ hi => hi.basis.lift hi.lift _ _,close H hd E,entries H hd⟩

def NonlinearTest (R : Regime ι) (v : Normal) (U : Family N)
    (M : Fin r₀ → Cylinder) (β : Weight B) (α θ : ι → ℝ)
    (f : ι → Fin k → Field N) (e : ι → Fin k → Packet r₀) :=
  ∀ n (K : ℝ), ∀ᶠ i in (under R (cover R v M α θ n)).l,
    ∀ ξ : E k, ‖ξ‖ ≤ 1 → FieldEnergy.Test v B U β (density N) M (R.h i) (f i) (e i) ξ (R.h i ^ K)

lemma Linear.aligned (H : Linear R ν₀ D U P₀ 𝓜 β (levels α θ) f₀ e₀ g₀)
    (ht : NonlinearTest R ν₀ U 𝓜 β α θ f₀ e₀) : Aligned R ν₀ D U P₀ 𝓜 β α θ f₀ e₀ := by
  refine ⟨H.model,fun n K => ?_,fun K => ?_,ht⟩
  · filter_upwards [H.lift,eventually_all.mpr fun j => (H.spatial j n).flat K] with i hi hh j
    exact ⟨_,hi j,hh j⟩
  · exact eventually_all.mpr fun j => eventually_all.mpr fun q =>
      ((H.entries j q) K).mono fun _ h => (Real.norm_eq_abs _).symm.le.trans h

end Corner.FrameMatch
