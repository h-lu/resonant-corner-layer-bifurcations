module
public import Resonant.CenterMotion.Off
public import Resonant.JetEnergy.Moving
public import Resonant.Cluster.Conclusion

@[expose] public noncomputable section
namespace Corner.EndGraph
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
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B}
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

open FrameMatch
variable {Y₀ : Cylinder} {L₁ : Corner.Levels} {ψ : Traveling} {n₁ m₁ : ι → ℕ}
  {P₃ : Feet N 1} {k₁ : ι → Cluster.Levels k}

open CenterMotion Mixed
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var
  shrink_fst inv_power)
variable {P d₁ X₁ X₂ : ℝ} {e₁ : ι → Fin k → Packet 1} {F₁ : ι → ℝ → Frame B k}
    {M₁ : ι → ℝ → MatrixR k}

abbrev Control (R : Regime ι) (β : Weight B) (U : Family N) (L L₀ P : ℝ)
    (δ : ι → ℝ) (F : ι → ℝ → Frame B k) (M : ι → ℝ → MatrixR k)
    (d : ℝ) (A : ι → ChartData B k) :=
  Controlled β U (density N) (boxes R P) Prod.snd (CenterMotion.interval R ∘ Prod.fst)
    true (δ ∘ Prod.fst) (F ∘ Prod.fst) (M ∘ Prod.fst) d L L₀ (A ∘ Prod.fst)

lemma resize_aux (H : Controlled β U c R τ S₀ true δ F₁ M₁ d₁ L L₀ A₁) :
    ∀ᶠ m : ℝ in atTop, ∀ᶠ m₀ : ℝ in atTop, ∀ᶠ i in R.l,
      ClusterSlice B.d U β.field c (R.h i) (tick true (R.h i) (τ i)) (τ i) m m₀
        (S₀ i) (A₁ i).chart := by
  filter_upwards [eventually_ge_atTop L,eventually_gt_atTop (0:ℝ)] with m hm hp
  filter_upwards [H.patch.covers H.setting H.driven.toScaled] with m₀ hc
  filter_upwards [H.patch.system_near H.setting,H.traced.near,hc m hp,R.scale]
    with i hs ht hb hi
  have hv := hs.self_of_nhds
  dsimp only at hv
  have he := H.traced.sys i
  unfold stream at he
  rw [← he] at hv
  have hh := ht.self_of_nhds.chart hv
  rw [← he,← H.traced.scale] at hb
  have ha := Real.rpow_pos_of_pos hi.1 L
  exact hh.clusterSlice hi.1 ((Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hm).trans_lt
    (show R.h i ^ L < 3 * R.h i ^ L by linarith)) hb

variable (H : Control R β U L L₀ P δ F₁ M₁ d₁ A₁)
include H

lemma resize :
    ∀ᶠ m : ℝ in atTop, ∀ᶠ m₀ : ℝ in atTop, ∀ᶠ i in R.l, ∀ t, |t| ≤ R.h i ^ P →
      ClusterSlice B.d U β.field (density N) (R.h i) (timeH (R.h i) t) t m m₀
        (CenterMotion.interval R i) (A₁ i).chart := by
  filter_upwards [resize_aux H] with m hm
  filter_upwards [hm] with m₀ hm₀
  exact boxes_iff.mp hm₀

lemma charts :
    StaticFrames.Charts R β U (density N) (CenterMotion.interval R) A₁ := by
  have h := JetEnergy.pull H (JetEnergy.center R P) (fun _ => rfl)
  refine ⟨JetEnergy.moving h,?_⟩
  filter_upwards [resize H] with m hm
  filter_upwards [hm] with m₀ hm₀
  filter_upwards [hm₀,R.pos] with i hi hp
  simpa only [timeH,Real.exp_zero,mul_one] using hi 0 (by rw [abs_zero]; positivity)

end Corner.EndGraph
