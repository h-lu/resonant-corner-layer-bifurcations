module
public import Resonant.FibreInverse.Fredholm

@[expose] public noncomputable section
namespace Corner.FibreInverse
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Nonlinear Folds Reduce Cluster Away Isolate JetEnergy
open FibreAction FibreBase LogBounds
variable {ι : Type} {R : Regime ι} {N n m k l : ℕ} {B : Base N}
    {β : Weight B} {G : Symmetries B} {U : Family N}
    {v : Normal} {S : Meridian.Scale} {M : Fin l → Cylinder}
    {a b c h t d L K : ℝ} {u w p q : X B} {x y : E n} {T Z : Frame B n}
    {α θ σ : ι → ℝ} {δ : Bool} {W P Q H₀ : ι → X B}
    {F Z₀ : ι → Frame B n} {ξ η : ι → E n}
    {e : ι → Fin n → Packet l} {J : ι → Packet l → X B}
    {r₀ r₁ : ι → Packet l} {I : ι → Set ℝ}
open PacketBounds (Tame)
open BandRank (Minimum)
open FibreTrial (scalar)
open FibreFrame
open FibreSpectrum (Surplus)
open SlowScale (Decides)
open DirectTransfer (embed)


lemma Bounds.growth (H : Bounds R G β U σ F) (hd : Decides R)
    (hw : ∀ᶠ i in R.l, W i ∈ G.fixed)
    (hp : Cost R false P)
    (he : ∀ᶠ i in R.l, Penal β (R.h i) (σ i) (ref B U (R.h i)) (F i) (W i) (P i)) :
    Cost R false W := by
  rcases SlowScale.dichotomy hd (fun i => ‖W i‖⁻¹) with h|⟨_,h⟩
  · rcases hd (fun i => W i = 0) with hz|hz
    · exact (Cost.zero R false).congr hz
    let a := fun i => ‖W i‖⁻¹
    have h₁ : ∀ᶠ i in R.l, a i • W i ∈ G.fixed ∧ ‖a i • W i‖ = 1 := by
      filter_upwards [hw,hz] with i hi hn
      refine ⟨G.fixed.smul_mem _ hi,?_⟩
      rw [norm_smul,Real.norm_eq_abs,show a i = ‖W i‖⁻¹ from rfl,
        abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
    have h₂ := H.separate (W := fun i => a i • W i) h₁ (scalar h hp)
      (he.mono fun i hi => Penal.smul hi (a i))
    exact (Cost.zero R false).congr (h₂.mono fun _ hi => hi.elim)
  · apply Cost.of_le h
    exact Eventually.of_forall fun _ => by simp

abbrev Endo (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] := Y →L[ℝ] Y
abbrev EndCost (R : Regime ι) (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : ι → Endo Y) := Cost R false D
abbrev Solver (G : Symmetries B) := Endo ↥G.fixed

def Inverts (G : Symmetries B) (β : Weight B) (h c : ℝ) (u : X B)
    (T : Frame B n) (D : Solver G) :=
  ∀ w p : G.fixed, Penal β h c u T w p ↔ D p = w

lemma exist (D : DataAt G β u T) (hh : 0 < h)
    (hi : ∀ w ∈ G.fixed, Penal β h c u T w 0 → w = 0) :
    ∃ A : Solver G, Inverts G β h c u T A := by
  refine ⟨(D.lhs h c).inverse.comp (D.rhs h),fun w p => ?_⟩
  rw [D.iff_eq,ContinuousLinearMap.comp_apply,(D.invertible hh hi).inverse_apply_eq,eq_comm]

structure Green (R : Regime ι) (G : Symmetries B) (β : Weight B) (U : Corner.Family N)
    (σ : ι → ℝ) (F : ι → Frame B n) (D : ι → Solver G) : Prop extends Bounds R G β U σ F where
  inverse : ∀ᶠ i in R.l, Inverts G β (R.h i) (σ i) (ref B U (R.h i)) (F i) (D i)
  cost : EndCost R ↥G.fixed D

theorem Bounds.solver (H : Bounds R G β U σ F) (hd : Decides R) :
    ∃ D : ι → Solver G, Green R G β U σ F D := by
  have hs : ∀ᶠ i in R.l, ∃ D : Solver G, ∃ _ : Unit,
      Inverts G β (R.h i) (σ i) (ref B U (R.h i)) (F i) D := by
    filter_upwards [H.data,R.pos,H.injective hd] with i hi hp hh
    obtain ⟨D,hD⟩ := exist hi hp hh
    exact ⟨D,(),hD⟩
  obtain ⟨D,_,hD⟩ := ReverseTransfer.select₂ hs
  refine ⟨D,H,hD,RankOne.operator_cost (Y := ↥G.fixed) (W := ↥G.fixed) (T := D) ?_⟩
  intro p hp
  have hc : Cost R false (fun i => (p i : X B)) := hp
  exact H.growth hd (W := fun i => (D i (p i) : X B))
    (Eventually.of_forall fun i => (D i (p i)).2) hc
    (hD.mono fun i hi => (hi _ (p i)).mpr rfl)

end Corner.FibreInverse
