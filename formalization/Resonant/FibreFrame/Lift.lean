module
public import Resonant.FibreFrame.Selection

@[expose] public noncomputable section
namespace Corner.FibreFrame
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


abbrev lifted (J : ι → Packet l → X B) (e : ι → Fin n → Packet l) (i : ι) :=
  spanMap B (fun j => J i (e i j))

@[simp] lemma column (J : ι → Packet l → X B) (e : ι → Fin n → Packet l) (i : ι) (j : Fin n) :
    lifted J e i (axis j) = J i (e i j) := span_axis ..

set_option linter.concreteInstances false
variable [warp : FibreGauge.Warp] {c₀ : Line}

lemma homogeneous (H : FibreTrial.Transfer R v M G U β c₀ J) (he : Modes R v M K e) (j : Fin n) :
    ∃ w : ι → X B, Cost R true w ∧ ∀ᶠ i in R.l,
      Acts (R.h i) (ref B U (R.h i)) (J i (e i j)) (β.density * w i) := by
  obtain ⟨b,hb,hm⟩ := he.eigen j
  obtain ⟨w,hw,ha⟩ := H.action (he.tame j) (Tame.zero R M) hb
    (hm.mono fun _ h => PacketBounds.homogeneous h)
  refine ⟨w,hw.congr ?_,ha⟩
  filter_upwards [H.zero] with i hi
  rw [hi,sub_zero]

theorem trial (H : FibreTrial.Transfer R v M G U β c₀ J) (he : Modes R v M K e)
    (hc : Cost R false (fun i => c₀ (R.h i))) :
    Trial R G β U (fun i => c₀ (R.h i)) (lifted J e) := by
  refine ⟨hc,column_cost fun j => (H.bounded (he.tame j)).congr (Eventually.of_forall
    fun i => column J e i j),?_,gram_cost ?_,?_⟩
  · filter_upwards [eventually_all.mpr fun j => H.fixed (he.tame j)] with i hi x
    rw [lifted,span_apply]
    exact Submodule.sum_mem _ fun j _ => G.fixed.smul_mem _ (hi j)
  · intro j k
    apply (H.mass (he.tame j) (he.tame k)).congr
    filter_upwards [he.frame] with i hi
    rw [column,column,hi.2.2.1]
  · choose w hw ha using homogeneous H he
    let Z := fun i => spanMap B (fun j => w j i)
    refine ⟨Z,column_cost fun j => (hw j).congr (Eventually.of_forall fun _ => span_axis ..),?_⟩
    filter_upwards [eventually_all.mpr ha] with i hi
    apply acts_columns
    intro j
    rw [column,show Z i (axis j) = w j i from span_axis ..]
    exact hi j

end Corner.FibreFrame
