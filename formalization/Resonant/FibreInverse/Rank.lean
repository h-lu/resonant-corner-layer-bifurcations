module
public import Resonant.FibreFrame.Lift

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


/-- The original linearized equation with the trial-space penalty added. -/
def Penal (β : Weight B) (h c : ℝ) (u : X B) (T : Frame B n) (w p : X B) :=
  Acts h u w (β.density * (p - T (dual β c T w)))

structure DataAt (G : Symmetries B) (β : Weight B) (u : X B) (T : Frame B n) : Prop where
  weight : β.vec ∈ G.fixed
  base : u ∈ G.fixed
  range : ∀ x, T x ∈ G.fixed

structure Bounds (R : Regime ι) (G : Symmetries B) (β : Weight B) (U : Family N)
    (σ : ι → ℝ) (F : ι → Frame B n) : Prop extends Trial R G β U σ F where
  weight : β.vec ∈ G.fixed
  ready : Prepared G U R
  rank : ∃ K : ℝ, ∀ᶠ i in R.l, ¬ Surplus G β (ref B U (R.h i)) (R.h i) (R.h i ^ K) n

lemma Bounds.data (H : Bounds R G β U σ F) :
    ∀ᶠ i in R.l, DataAt G β (ref B U (R.h i)) (F i) :=
  (H.ready.fixed.and H.fixed).mono fun _ h => ⟨H.weight,h.1,h.2⟩

lemma null (β : Weight B) (T : Frame B n) (w : X B) (hm : m ≤ n) (f : Fin m → X B) :
    ∃ x : E n, ∃ t : ℝ, max ‖x‖ ‖t‖ = 1 ∧ ∀ i, β.mass (T x + t • w) (f i) = 0 := by
  let L : (E n × ℝ) →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun i =>
    (β.mass (f i)).toLinearMap.comp
      (T.toLinearMap.comp (LinearMap.fst _ _ _) +
        (LinearMap.snd ℝ (E n) ℝ).smulRight w)
  obtain ⟨z,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simp [Module.finrank_prod,E]; omega))
  let y := ‖z‖⁻¹ • z
  have hy : ‖y‖ = 1 := by
    rw [show y = _ from rfl,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have ha : L y = 0 := by simp [y,LinearMap.mem_ker.mp hz]
  refine ⟨y.1,y.2,hy,fun i => ?_⟩
  rw [β.comm]
  exact congrFun ha i

lemma combination (H : DataAt G β u T) (hs : ¬ Surplus G β u h a n)
    (hf : ∀ x, Acts h u (T x) (β.density * Z x)) (hw : w ∈ G.fixed)
    (he : Acts h u w (β.density * p)) :
    ∃ x : E n, ∃ t : ℝ, max ‖x‖ ‖t‖ = 1 ∧
      a * ‖embed β (T x + t • w)‖ ≤ ‖embed β (Z x + t • p)‖ := by
  by_contra! hn
  apply hs
  intro m hm f
  obtain ⟨x,t,hx,hf'⟩ := null β T w hm f
  refine ⟨_,G.fixed.add_mem (H.range x) (G.fixed.smul_mem t hw),Z x + t • p,?_,hf',hn x t hx⟩
  rw [mul_add,mul_smul_comm]
  exact (hf x).add (he.smul t)

end Corner.FibreInverse
