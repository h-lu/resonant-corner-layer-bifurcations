module
public import Resonant.LiftError.Uniform
public import Resonant.FrameMatch.Transport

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

lemma setting (A : TubeChart.Assembly ν₀ B.d D U P₀ 𝓜 β.field) :
    Setting β U (density N) :=
  ⟨⟨ν₀,D,A.calibrated,A.label,A.reference⟩,BandTransfer.multiplier β⟩

lemma zero (B : Base N) (D : Set (E N)) (P₀ : Feet N r₀) (𝓜 : Fin r₀ → Cylinder) (ε h : ℝ) :
    PacketLift.Raised B.d D P₀ 𝓜 ε h 0 0 := by
  have hz : PacketLift.cut 𝓜 h 0 = 0 := by
    funext j p
    simp [PacketLift.cut,PacketLift.values,evaluatePacket]
  refine ⟨Packets.zero _,?_,contDiff_const,by simp,?_⟩
  · rw [hz]
    exact ⟨fun _ _ => rfl,fun _ _ _ => by simp [PacketLift.formula]⟩
  · rw [hz]
    exact ⟨continuousOn_const,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => by simp⟩

lemma acts (ht : At B U h) (hf : ClassicalField B.d f)
    (hu : Reduce.Realizes B f u) (hg : Reduce.Realizes B g v)
    (hp : Reduce.Realizes B (LiftError.error B.d U β.field h b f g) p) :
    Acts h (ref B U h) u (β.density * (p + v + b • u)) := by
  refine Acts.of_classical ht.pos hf (LogBounds.ref_real ht) hu (fun x _ => ?_)
  rw [ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,smul_eq_mul,β.den,← hp,← hg,← hu,LiftError.error,Tphys]
  have hn := (β.pos _ x.property).ne'
  field_simp
  ring

def lift (B : Base N) (h : ℝ) (f : Field N) := scale N h • Away.trace B f

lemma represents (hh : 0 < h) (hf : Smooth B.d.closed f) :
    Reduce.Realizes B f ((scale N h)⁻¹ • lift B h f) := by
  rw [lift,inv_smul_smul₀ (scale_pos N hh).ne']
  exact Away.trace_eq B hf

lemma equation (ht : At B U h) (hf : ClassicalField B.d f) (hs : Smooth B.d.closed f)
    (hp : Smooth B.d.closed (LiftError.error B.d U β.field h b f 0)) :
    Acts h (ref B U h) (lift B h f)
      (β.density * (lift B h (LiftError.error B.d U β.field h b f 0) + b • lift B h f)) := by
  have he := acts ht hf (Away.trace_eq B hs)
    (show Reduce.Realizes B (0 : Field N) 0 from fun _ => rfl) (Away.trace_eq B hp)
  rw [add_zero] at he
  simpa only [lift,← mul_smul_comm,smul_add,smul_comm (scale N h) b] using he.smul (scale N h)

end Corner.PacketTrial
