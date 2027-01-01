module
public import Resonant.FrameMatch.Match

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

structure DataAt (β : Weight B) (U : Family N) (v : Normal) (D : Set (E N))
    (P₀ : Feet N r₀) (𝓜 : Fin r₀ → Cylinder) (h : ℝ) (I : Set ℝ)
    (l : Fin k → ℝ) (y : Fin k → X B) (T : Frame B k) (M : MatrixR k)
    (x : Fin k → E k) (e : Fin k → Packet r₀) (f g : Fin k → Field N) : Prop where
  system : Nonempty (Packets.System v 𝓜 h)
  basis : Basis v 𝓜 h I l e
  lift : Lift B D P₀ 𝓜 h e g y
  physical : StaticFrames.Ready β U (density N) h I f
  coords : Coordinates β U h f T M x

def Data (β : Weight B) (U : Family N) (v : Normal) (D : Set (E N))
    (P₀ : Feet N r₀) (𝓜 : Fin r₀ → Cylinder) (R : Regime ι) (I : ι → Set ℝ)
    (l : ι → Fin k → ℝ) (y : ι → Fin k → X B) (T : ι → Frame B k) (M : ι → MatrixR k)
    (x : ι → Fin k → E k) (e : ι → Fin k → Packet r₀)
    (f g : ι → Fin k → Field N) :=
  ∀ᶠ i in R.l, DataAt β U v D P₀ 𝓜 (R.h i) (I i) (l i) (y i) (T i) (M i)
    (x i) (e i) (f i) (g i)

variable (H : Data β U ν₀ D P₀ 𝓜 R S₀ l₀ v₀ T₀ D₀ x₀ e₀ f₀ g₀)
    (hd : Fixed R l₀ v₀ T₀ D₀ d₀)
include H hd

lemma close (E : Setting β U (density N)) (j : Fin k) (n : ℕ) :
    Spatial R true B.d n (fun i => onFrame (g₀ i) (d₀ i) (x₀ i) j - f₀ i j) := by
  have hc := cost hd.ortho (H.mono fun _ h => h.coords.ortho) j
  have hp := (E.factor_path (R := R) (τ := fun _ => 0) false tendsto_const_nhds 0).2.val
  have hs : Cost R false (fun i => (scale N (R.h i))⁻¹) := hp
  have ht := (sum_jets Finset.univ fun q => (hd.jets q n).smul
    (hc.clm (EuclideanSpace.proj q))).smul hs
  refine ht.spatial ?_ ?_
  · filter_upwards [H] with i hi z hz
    have hg : ∀ j, Smooth B.d.closed (g₀ i j) := fun j => (hi.lift.fields j).1
    exact (synth_smooth hg _ z hz).sub (hi.physical.2 j _ hz)
  · filter_upwards [H,hd.ortho] with i hi ho
    exact hi.lift.diff ho hi.coords j

lemma entries (j q : Fin k) :
    Cost R true (fun i => FieldEnergy.entry B.d U β.field (density N) (R.h i) (f₀ i) j q -
      packetForm ν₀ 𝓜 (R.h i) (rotate (e₀ i) (d₀ i) (x₀ i) j)
        (rotate (e₀ i) (d₀ i) (x₀ i) q)) := by
  apply (entry_error hd (H.mono fun _ h => h.coords.ortho) j q).congr
  filter_upwards [H] with i hi
  rw [hi.coords.matrix,rotate,rotate,PacketFrame.form_diagonal hi.system.some
    (fun j => (hi.basis.modes j).2) hi.basis.frame]

end Corner.FrameMatch
