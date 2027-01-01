module
public import Resonant.FibreEnergy.Cost

@[expose] public noncomputable section
namespace Corner.FibreEnergy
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
open FibreInverse
variable {D : Solver G} {A : ι → Solver G} {V₀ V₁ V₂ : ι → X B}
    {c₀ : Line} {Φ : E n → ℝ} {Ψ : ι → E n → ℝ}


lemma penal_sub {z : X B} (hw : Penal β h c u T w p) (hz : Penal β h c u T z q) :
    Penal β h c u T (w-z) (p-q) := by
  rw [Penal,map_sub,map_sub,sub_sub_sub_comm,mul_sub]
  exact Acts.sub hw hz

lemma force (he : Acts h u w (β.density * p)) (c : ℝ) (T : Frame B n) :
    Penal β h c u T w (p + T (dual β c T w)) := by
  rw [Penal,add_sub_cancel_right]
  exact he

lemma flat (H : FibreInverse.Bounds R G β U σ F) (hd : Decides R)
    (hw : ∀ᶠ i in R.l, W i ∈ G.fixed)
    (hp : Cost R true P)
    (he : ∀ᶠ i in R.l, Penal β (R.h i) (σ i) (ref B U (R.h i)) (F i) (W i) (P i)) :
    Cost R true W := by
  rcases SlowScale.dichotomy hd (fun i => ‖W i‖) with h|⟨hz,h⟩
  · exact Cost.of_le h (Eventually.of_forall fun _ => (norm_norm _).ge)
  let a := fun i => ‖W i‖⁻¹
  have h₁ : ∀ᶠ i in R.l, a i • W i ∈ G.fixed ∧ ‖a i • W i‖ = 1 := by
    filter_upwards [hw,hz] with i hi hn
    refine ⟨G.fixed.smul_mem _ hi,?_⟩
    rw [norm_smul,Real.norm_eq_abs,show a i = ‖W i‖⁻¹ from rfl,abs_inv,abs_norm,inv_mul_cancel₀ hn]
  have h₂ := H.separate (W := fun i => a i • W i) h₁ (hp.smul h)
    (he.mono fun i hi => Penal.smul hi (a i))
  exact (Cost.zero R true).congr (h₂.mono fun _ hi => hi.elim)

lemma compare (H : FibreInverse.Green R G β U σ F A) (hd : Decides R)
    (hw : ∀ᶠ i in R.l, W i ∈ G.fixed) (hc : Cost R false W)
    (hq : ∀ᶠ i in R.l, Q i ∈ G.fixed)
    (hp : Cost R true (fun i => Q i - P i))
    (ht : Cost R true (fun i => dual β (σ i) (F i) (W i)))
    (he : ∀ᶠ i in R.l, Acts (R.h i) (ref B U (R.h i)) (W i) (β.density * P i)) :
    Approx R (fun i => solve G (A i) (Q i)) W := by
  have hf : Cost R true (fun i => Q i - (P i + F i (dual β (σ i) (F i) (W i)))) :=
    (hp.sub (apply_right H.bounded ht)).congr (Eventually.of_forall fun _ => sub_add_eq_sub_sub ..)
  refine ⟨hc,flat H.toBounds hd (hw.mono fun _ h => G.fixed.sub_mem (solve_mem G _ _) h) hf ?_⟩
  filter_upwards [H.inverse,hq,he] with i hi hi' h
  exact penal_sub (solves hi hi') (force h (σ i) (F i))

end Corner.FibreEnergy
