module
public import Resonant.FibreSolve.Small

@[expose] public noncomputable section
namespace Corner.FibreSolve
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
open FibreEnergy
open BallZero (Fourth)
open FibreGradient (gradient3)
variable {r : ι → ℝ} {p₀ : ι → X B}
open FibreScale
variable {s : ℝ} {V : E n → X B} {Y : ι → E n → X B}
open FibreGradient (mixed)


lemma cancel (β : Weight B) (p : X B) : β.density * (β.square * p) = p := by
  rw [← mul_assoc,mul_comm β.density,β.invert,_root_.one_mul]

lemma unscale (hw : Penal β h c u T w (load β T s p x w))
    (hz : x = dual β c T w) (hs : s • s • s • p = β.square * q) :
    Acts h u (s • w) (-(q+(s • w)^2)) := by
  rw [Penal,load,hz,sub_right_comm,sub_self,zero_sub] at hw
  have he := Acts.smul hw s
  rw [mul_neg,smul_neg,← mul_smul_comm,smul_add,smul_add,hs,mul_add,cancel,
    FibreEnergy.source,← mul_smul_comm,← mul_smul_comm,cancel] at he
  rw [sq,smul_mul_assoc,mul_smul_comm,add_comm]
  rw [sq] at he
  exact he

abbrev res (B : Base N) (U : Family N) (h : ℝ) := Away.trace B (residual B.d U h)

def Corrected (R : Regime ι) (G : Symmetries B) (U : Family N) :=
  ∃ W : ι → X B, Cost R true W ∧ ∀ᶠ i in R.l, W i ∈ G.fixed ∧
    Acts (R.h i) (ref B U (R.h i)) (W i) (-(res B U (R.h i) + W i ^ 2))

theorem correction_exists (H : FibreScale.Setup R G β U σ F A d) : Corrected R G U := by
  obtain ⟨r,Z,p,h⟩ := H.choose
  obtain ⟨Y,C⟩ := branch h
  have hz := zeros h C
  obtain ⟨ξ,_,he⟩ := ReverseTransfer.select₂ (P := fun i x (_ : Unit) =>
    ‖x‖ ≤ 1 ∧ x = dual β (σ i) (F i) (Y i x)) (hz.mono fun _ hi => hi.imp fun _ h' => ⟨(),h'⟩)
  have ht := C.values h (ξ := ξ) (he.mono fun _ hi => hi.1)
  refine ⟨_,scalar h.flat ht.bounded,?_⟩
  filter_upwards [he,ht.equation,ht.fixed,h.scale_rhs] with i hi hw hf hp
  exact ⟨G.fixed.smul_mem _ hf,unscale hw hi.2 hp⟩

end Corner.FibreSolve
