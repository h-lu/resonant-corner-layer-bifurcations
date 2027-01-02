module
public import Resonant.FibreSolve.Family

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


def load (β : Weight B) (T : Frame B n) (s : ℝ) (p : X B) (x : E n) (w : X B) :=
  T x - s • (FibreEnergy.source β w + s • p)

structure Values (R : Regime ι) (G : Symmetries B) (β : Weight B)
    (U : Family N) (σ : ι → ℝ) (F : ι → Frame B n) (r : ι → ℝ)
    (p₀ : ι → X B) (ξ : ι → E n) (W : ι → X B) : Prop where
  unit : ∀ᶠ i in R.l, ‖ξ i‖ ≤ 1
  bounded : Cost R false W
  fixed : ∀ᶠ i in R.l, W i ∈ G.fixed
  equation : ∀ᶠ i in R.l, Penal β (R.h i) (σ i) (ref B U (R.h i)) (F i) (W i)
    (load β (F i) (r i) (p₀ i) (ξ i) (W i))

lemma Branch.values (C : Branch R G β A F r p₀ Y) (H : FibreScale.Chosen R G β U σ F A d r Z₀ p₀)
    (hx : ∀ᶠ i in R.l, ‖ξ i‖ ≤ 1) :
    Values R G β U σ F r p₀ ξ (fun i => Y i (ξ i)) := by
  have he := (C.fixed.and hx).mono fun i h => h.1 _ h.2
  refine ⟨hx,?_,he.mono fun _ hi => hi.1.1,?_⟩
  · exact Cost.of_le (radii H.cost H.bounded) (he.mono fun _ h => h.1.2.trans (Real.le_norm_self _))
  filter_upwards [he,allowed H,H.inverse] with i hi ha ht
  exact (ht ⟨_,hi.1.1⟩ ⟨_,ha.arg (ξ i) hi.1.1⟩).2
    (Subtype.ext (by rw [← solve_eq]; exact hi.2.symm))

def defect (T : Frame B n) (s : ℝ) (x : E n) (w : X B) := s⁻¹ • (T x - w)

lemma defect_mem (ht : ∀ x, T x ∈ G.fixed) (hw : w ∈ G.fixed) (s : ℝ) (x : E n) :
    defect T s x w ∈ G.fixed :=
  G.fixed.smul_mem _ (G.fixed.sub_mem (ht x) hw)

lemma gram_apply (β : Weight B) (c : ℝ) (T : Frame B n) (x : E n) :
    gram β c T x = dual β c T (T x) - x := rfl

lemma defect_eq (hs : 0 < s) (he : Acts h u (T x) (β.density * Z x))
    (hw : Penal β h c u T w (load β T s p x w)) :
    Penal β h c u T (defect T s x w)
      (FibreEnergy.source β w + s • p + (s⁻¹ • Z) x + T ((s⁻¹ • gram β c T) x)) := by
  have hd := Penal.smul (penal_sub (force he c T) hw) s⁻¹
  unfold defect
  convert hd using 1
  rw [load,sub_sub_eq_add_sub,smul_sub,smul_add,smul_add,inv_smul_smul₀ hs.ne',
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,gram_apply,map_smul,map_sub,smul_sub]
  abel

end Corner.FibreSolve
