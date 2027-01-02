module
public import Resonant.FieldEnergy.Project

@[expose] public noncomputable section
namespace Corner.FieldEnergy
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable {P₀ : Cluster.System B k} {e : Fin k → Field N} {φ₁ : E N → ℂ}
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

lemma from_fields (H : AtChart β U c h u p I T D a s A₀ 0 r)
    (hf : ClassicalField B.d f) (hw : Reduce.Realizes B f w)
    (hq : Reduce.Realizes B (discrepancy B U β h (A₀.basis 0) ξ η f) q) :
    w - response (A₀.sys 0) ξ = (A₀.sys 0).frame (coeffs B.d β.field c h (A₀.basis 0) f) +
      (A₀.sys 0).inv q := by
  have he : Acts h u w (put T s ξ ^ 2 + q - β.density * put T s η) := by
    apply Acts.of_classical H.data.selected.gap.pos hf H.data.base hw
    intro y _
    rw [ContinuousMap.sub_apply,ContinuousMap.add_apply,ContinuousMap.mul_apply,
      ContinuousMap.pow_apply,← synth_rep H.basis.rep ξ y,← synth_rep H.basis.rep η y,
      β.den,← hq,discrepancy]
    ring
  rw [coeffs_rep H.data.square H.data.nz H.basis.rep hw,H.data.eq]
  exact residual H.data.selected.gap H.data.nz he

lemma remove (H : Present β U c h I A₀) (hf : ClassicalField B.d f) (hw : Reduce.Realizes B f w)
    (hq : Reduce.Realizes B (discrepancy B U β h (A₀.basis 0) ξ η f) q) :
    w - response (A₀.sys 0) ξ = (A₀.sys 0).frame (coeffs B.d β.field c h (A₀.basis 0) f) +
      (A₀.sys 0).inv q := by
  obtain ⟨_,_,_,_,_,_,_,_,H⟩ := H
  exact from_fields H hf hw hq

lemma input_real (H : Present β U c h I A₀) (ξ : E k) :
    Reduce.Realizes B (synth (A₀.basis 0) ξ) (input (A₀.sys 0) ξ) := by
  obtain ⟨_,_,_,_,_,_,_,_,H⟩ := H
  rw [H.data.eq]
  exact synth_rep H.basis.rep _

lemma error_real (H : Present β U c h I A₀) (hf : ClassicalField B.d f) (ξ η : E k) :
    ∃ q, Reduce.Realizes B (discrepancy B U β h (A₀.basis 0) ξ η f) q := by
  obtain ⟨_,_,_,_,_,_,_,_,H⟩ := H
  exact ⟨res B (read_error (β := β) hf H.data.reg H.basis.classical ξ η),fun _ => rfl⟩

def pairing (d : Data N) (e : Fin k → Field N) (ξ : E k) (f : Field N) :=
  ∫ y in d.Ω, (synth e ξ y)^2 * f y

lemma pairing_rep (H : Present β U c h I A₀) (hw : Reduce.Realizes B f w) (ξ : E k) :
    pairing B.d (A₀.basis 0) ξ f = pair B (input (A₀.sys 0) ξ^2) w :=
  (pair_rep (f := fun y => synth (A₀.basis 0) ξ y ^ 2) (power_real (input_real H ξ) 2) hw).symm

end Corner.FieldEnergy
