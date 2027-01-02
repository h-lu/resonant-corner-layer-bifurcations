module
public import Resonant.StaticFrames.Frame

@[expose] public noncomputable section
namespace Corner.StaticFrames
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
open Crossing Up

variable {F : ι → ℝ → Cluster.Frame B k} {D' : ι → ℝ → MatrixR k} {d P : ℝ}

lemma shrink (H : Controlled β U c R (fun _ => 0) S₀ false δ F D' d L L₀ A₁) :
    ∀ᶠ m : ℝ in atTop, ∀ᶠ m₀ : ℝ in atTop, ∀ᶠ i in R.l,
      ClusterSlice B.d U β.field c (R.h i) (R.h i) 0 m m₀ (S₀ i) (A₁ i).chart := by
  filter_upwards [eventually_ge_atTop L,eventually_gt_atTop (0:ℝ)] with m hm hp
  filter_upwards [H.patch.covers H.setting H.driven.toScaled] with m₀ hc
  filter_upwards [H.patch.system_near H.setting,H.traced.near,hc m hp,R.scale] with i hs ht hb hi
  have hv := hs.self_of_nhds
  dsimp only at hv
  have he := H.traced.sys i
  unfold stream at he
  rw [← he] at hv
  have hh := (ht.self_of_nhds.chart hv)
  rw [← he,← H.traced.scale] at hb
  have ha := Real.rpow_pos_of_pos hi.1 L
  exact hh.clusterSlice hi.1 ((Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hm).trans_lt
    (show R.h i ^ L < 3 * R.h i ^ L by linarith)) hb

def Charts (R : Regime ι) (β : Weight B) (U : Family N) (c : Line)
    (S : ι → Set ℝ) (A : ι → ChartData B k) :=
  FamilyBounds R β U c S A ∧
  ∀ᶠ m : ℝ in atTop, ∀ᶠ m₀ : ℝ in atTop, ∀ᶠ i in R.l,
    ClusterSlice B.d U β.field c (R.h i) (R.h i) 0 m m₀ (S i) (A i).chart

lemma Charts.ready (ha : Charts R β U c S₀ A₁) :
    ∀ᶠ i in R.l, Ready β U c (R.h i) (S₀ i) ((A₁ i).basis 0) := by
  obtain ⟨m,hm⟩ := ha.2.exists
  obtain ⟨m₀,hm₀⟩ := hm.exists
  exact hm₀.mono fun _ h => from_slice h

theorem build (E₀ : Setting β U c) (hr : 0 < r)
    (hs : ∀ᶠ i in R.l, Static β U c (R.h i) (radius R a i) r (S₀ i) k) :
    ∃ A : ι → ChartData B k, Charts R β U c S₀ A := by
  obtain ⟨L,hL⟩ := ((E₀.fixed_windows hr hs).constructed E₀).exists
  obtain ⟨L₀,hL₀⟩ := hL.exists
  obtain ⟨P,δ,T,D,d,A,C⟩ := hL₀.exists
  have h := JetEnergy.pull C (JetEnergy.center R P) (fun _ => rfl)
  exact ⟨A,family h,shrink h⟩

end Corner.StaticFrames
