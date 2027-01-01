module
public import Resonant.StaticFrames.Shrink

@[expose] public noncomputable section
namespace Corner.Coverage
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
open StaticFrames
open scoped Filter
variable {P Q : ι → Prop} {G : ℕ → ι → Prop} {A₂ : ℕ → ι → ChartData B k}

def under (R : Regime ι) (P : ι → Prop) : Regime ι :=
  ⟨R.l ⊓ 𝓟 {i | P i},R.h,R.down.mono_left inf_le_left⟩

lemma under_iff : (∀ᶠ i in (under R P).l, Q i) ↔ ∀ᶠ i in R.l, P i → Q i :=
  eventually_inf_principal

lemma under_mem (R : Regime ι) (P : ι → Prop) : ∀ᶠ i in (under R P).l, P i :=
  under_iff.mpr (Eventually.of_forall fun _ => id)

lemma below (R : Regime ι) (P : ι → Prop) : (under R P).l ≤ R.l := inf_le_left

lemma narrow (h : ∀ᶠ i in R.l, P i → Q i) : (under R P).l ≤ (under R Q).l := by
  apply le_inf (below R P)
  exact le_principal_iff.mpr (under_iff.mpr h)

def Chosen {Z : Type} (R : Regime ι) (P : ι → Prop) (G : ℕ → ι → Prop)
    (A : ι → Z) (F : ℕ → ι → Z) (n : ℕ) :=
  ∀ᶠ i in R.l, P i → ∃ m ≤ n, G m i ∧ A i = F m i

namespace Chosen

variable {Z : Type} {A₀ : ι → Z} {F₀ : ℕ → ι → Z}
    (H : Chosen R P G A₀ F₀ n)
include H

lemma glue {J : ι → Z → Prop} (hs : ∀ m ≤ n, ∀ᶠ i in (under R (G m)).l, J i (F₀ m i)) :
    ∀ᶠ i in (under R P).l, J i (A₀ i) := by
  apply under_iff.mpr
  have he := (eventually_all_finite (finite_Iic n)).mpr fun m hm => under_iff.mp (hs m hm)
  filter_upwards [H,he] with i hi hh hp
  obtain ⟨m,hm,hg,ha⟩ := hi hp
  rw [ha]
  exact hh m hm hg

lemma cost {F : ι → Z → Y} {b : Bool}
    (hs : ∀ m ≤ n, Cost (under R (G m)) b (fun i => F i (F₀ m i))) :
    Cost (under R P) b (fun i => F i (A₀ i)) := by
  cases b with
  | true =>
    intro K
    exact H.glue (J := fun i z => ‖F i z‖ ≤ R.h i ^ K) fun m hm => hs m hm K
  | false =>
    obtain ⟨a,ha,he⟩ := ((eventually_gt_atTop (0:ℝ)).and
      ((eventually_all_finite (finite_Iic n)).mpr (fun m hm => rate_poly (hs m hm)))).exists
    exact Cost.of_le (Variation.Growth.power (under R P).scale ha (-a))
      (H.glue (J := fun i z => ‖F i z‖ ≤ a * R.h i ^ (-a)) he)

end Chosen

end Corner.Coverage
