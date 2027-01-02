module
public import Resonant.PacketTests.Square

@[expose] public noncomputable section
namespace Corner.PacketTests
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
variable {g₃ g₄ : ι → Field N} {π₀ : ι → E k} {Y₁ : ι → Packet r₀}

lemma factor (A : TubeChart.Assembly ν₀ B.d D U P₀ 𝓜 β.field) (R : Regime ι) :
    Cost R false (fun i => density N (R.h i)) := by
  have hh := PacketTrial.normalized (PacketTrial.setting A) R
  exact (hh.mul hh).congr (R.pos.mono fun _ hi => (scale_square N hi).symm.trans (sq _))

lemma mass (β : Weight B) {V' W' : ι → X B} (hv : Approx R V V') (hw : Approx R W₀ W') :
    Approx R (fun i => β.mass (V i) (W₀ i)) (fun i => β.mass (V' i) (W' i)) := by
  have ht := (Approx.refl (Cost.const R β.density)).mul hv
  simp only [Cluster.Weight.mass_left]
  refine ⟨Isolate.pair_right ht.right hw.right,?_⟩
  apply ((Isolate.pair_left ht.diff hw.left).add (Isolate.pair_right ht.right hw.diff)).congr
  exact Eventually.of_forall fun i => by
    dsimp only
    rw [map_sub,sub_apply,map_sub]
    abel

lemma Matched.pair (A : PacketLift.Range ν₀ B.d D U P₀ 𝓜 β.field ε)
    (hc : PacketBounds.Control ν₀ 𝓜 S₁) (H : Matched R B D P₀ 𝓜 U₁ g₁)
    (G : Matched R B D P₀ 𝓜 U₂ g₂) :
    Cost R true (fun i => weighted B.d β.field (density N) (R.h i) (g₁ i) (g₂ i) -
      packetPair (U₁ i) (U₂ i)) := by
  obtain ⟨f,hf,h₁⟩ := H.close
  obtain ⟨g,hg,h₂⟩ := G.close
  have he := PacketMass.weighted_error hc A H.tame G.tame hf hg
  have hd := (Approx.refl (factor A.toAssembly R)).mul (mass β h₁ h₂)
  apply (hd.diff.add he).congr
  filter_upwards [H.smooth,G.smooth,hf,hg] with i hi hj hk hl
  rw [weighted_real β _ _ (Away.trace_eq B hi) (Away.trace_eq B hj),
    weighted_real β _ _ (Away.trace_eq B hk.1) (Away.trace_eq B hl.1)]
  exact (sub_add_sub_cancel _ _ _).symm

lemma product_pair (β : Weight B) (h : ℝ) (f g : Field N) :
    weighted B.d β.field (density N) h (product β.field f) g =
      density N h * ∫ x in B.d.Ω, (f x)^2 * g x := by
  rw [weighted,← integral_const_mul]
  refine setIntegral_congr_fun B.ok.isOpen.measurableSet fun x hx => ?_
  have hb := (β.pos _ (subset_closure hx)).ne'
  unfold product
  field_simp

theorem Matched.cubic (A : PacketLift.Range ν₀ B.d D U P₀ 𝓜 β.field ε)
    (hc : PacketBounds.Control ν₀ 𝓜 S₁) (H : Matched R B D P₀ 𝓜 U₁ g₁)
    (G : Matched R B D P₀ 𝓜 U₂ g₂) :
    Cost R true (fun i => density N (R.h i) * (∫ x in B.d.Ω, (g₁ i x)^2 * g₂ i x) -
      packetPair (packetSquare 𝓜 (R.h i) (U₁ i)) (U₂ i)) := by
  exact ((H.square A hc).pair A hc G).congr (Eventually.of_forall fun _ =>
    congrArg (fun a => a - _) (product_pair β _ _ _).symm)

end Corner.PacketTests
