module
public import Resonant.PacketTrial.Realize

@[expose] public noncomputable section
namespace Corner.PacketTrial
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

open PacketBounds FrameMatch
variable {S₁ : Meridian.Scale} {g₁ g₂ : ι → Field N} {U₁ U₂ : ι → Packet r₀}
    {u₁ u₂ : Packet r₀}

lemma normalized (E : Setting β U (density N)) (R : Regime ι) :
    Cost R false (fun i => scale N (R.h i)) :=
  (E.factor_path (R := R) (τ := fun _ => 0) false tendsto_const_nhds 0).1.val

lemma cost (R : Regime ι) (ha : ∀ᶠ i in R.l, |ℓ i| ≤ S) :
    Cost R false ℓ :=
  constant_rate (S := S) (ha.mono fun _ h => (Real.norm_eq_abs _).le.trans h)

lemma residual (A : PacketLift.Range ν₀ B.d D U P₀ 𝓜 β.field ε)
    (H : PacketBounds.Control ν₀ 𝓜 S₁) (hu : Tame R 𝓜 U₁) (hl : Cost R false ℓ)
    (hm : ∀ᶠ i in R.l, MMode ν₀ 𝓜 (R.h i) (ℓ i) (U₁ i))
    (hf : ∀ᶠ i in R.l, PacketLift.Raised B.d D P₀ 𝓜 ε (R.h i) (U₁ i) (g₁ i)) :
    let F := fun i => LiftError.error B.d U β.field (R.h i) (ℓ i) (g₁ i) 0
    (∀ᶠ i in R.l, Acts (R.h i) (ref B U (R.h i)) (lift B (R.h i) (g₁ i))
      (β.density * (lift B (R.h i) (F i) + ℓ i • lift B (R.h i) (g₁ i)))) ∧
    ∀ n, Away.Jets R true n (fun i => lift B (R.h i) (F i)) := by
  let E := setting A.toAssembly
  have he := LiftError.global_error A H.scale hu (Tame.zero R 𝓜) hl hf (g₂ := fun _ => 0)
    (Eventually.of_forall fun _ => zero ..) (hm.mono fun _ h => homogeneous h)
  have hs := (he 0).1
  refine ⟨?_,fun n => ?_⟩
  · filter_upwards [E.regular R,hf,hs] with i ht hi hp
    exact equation ht (hi.classical A) hi.cutoff.1 hp
  · exact (Away.Jets.of_spatial hs (hs.mono fun _ hi => Away.trace_eq B hi)
      (fun j => (he j).2) n).smul (normalized E R)

lemma mass (A : PacketLift.Range ν₀ B.d D U P₀ 𝓜 β.field ε)
    (H : PacketBounds.Control ν₀ 𝓜 S₁) (hu : Tame R 𝓜 U₁) (hv : Tame R 𝓜 U₂)
    (hf : ∀ᶠ i in R.l, PacketLift.Raised B.d D P₀ 𝓜 ε (R.h i) (U₁ i) (g₁ i))
    (hg : ∀ᶠ i in R.l, PacketLift.Raised B.d D P₀ 𝓜 ε (R.h i) (U₂ i) (g₂ i))
    (he : ∀ᶠ i in R.l, packetPair (U₁ i) (U₂ i) = a) :
    Approx R (fun i => β.mass (lift B (R.h i) (g₁ i)) (lift B (R.h i) (g₂ i))) (fun _ => a) := by
  refine ⟨Cost.const R a,?_⟩
  apply (PacketMass.weighted_error H A hu hv (hf.mono fun _ h => h.cutoff)
    (hg.mono fun _ h => h.cutoff)).congr
  filter_upwards [R.pos,hf,hg,he] with i hi h₁ h₂ h₃
  rw [h₃,DirectTransfer.scaled β hi (represents hi h₁.cutoff.1) (represents hi h₂.cutoff.1)]

end Corner.PacketTrial
