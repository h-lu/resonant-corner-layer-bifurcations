module
public import Resonant.JetEnergy.Unit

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

lemma null (G : Gap β h u T D 0 a) (ξ : E k) :
    right β h u T D (β.density * put T s ξ) = 0 := by
  change green β h u T D 0 (β.square * (β.density * put T s ξ)) = 0
  rw [β.cancel]
  apply G.invertible.injective
  rw [G.shift_green,map_zero,rest_apply,put_apply,map_smul,G.ortho,map_smul,sub_self,
    map_zero,map_zero]

lemma residual (G : Gap β h u T D 0 a) (hs : s ≠ 0)
    (he : Acts h u w (v^2 + q - β.density * put T s η)) :
    w - right β h u T D (v^2) = put T s (take β T s w) + right β h u T D q := by
  have hb := (G.back (p := -(v^2 + q - β.density * put T s η)) hs (by rwa [neg_neg])).1
  rw [map_neg,map_sub,map_add,null G,sub_zero] at hb
  rw [← hb]
  abel

def discrepancy (B : Base N) (U : Family N) (β : Weight B) (h : ℝ) (e : Fin k → Field N)
    (ξ η : E k) (f : Field N) : Field N :=
  fun y => P B.d h (U h) f y - (synth e ξ y)^2 + 1/(β.field y)^2 * synth e η y

lemma read_error (hf : ClassicalField B.d f) (hU : ClassicalField B.d (U h))
    (he : ∀ j, ClassicalField B.d (e j)) (ξ η : E k) :
    ContinuousOn (discrepancy B U β h e ξ η f) B.d.closed := by
  have hw : ContinuousOn β.field B.d.closed := fun _ hx =>
    (β.smooth _ hx).continuousAt.continuousWithinAt
  exact ((cont_P B h hU hf).sub ((classical_cont (synth_field he ξ)).pow 2)).add
    ((continuousOn_const.div (hw.pow 2) (fun x hx => pow_ne_zero _ (β.pos x hx).ne')).mul
      (classical_cont (synth_field he η)))

end Corner.FieldEnergy
