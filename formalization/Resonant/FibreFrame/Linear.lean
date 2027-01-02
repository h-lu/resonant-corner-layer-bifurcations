module
public import Resonant.FibreTrial.Transfer
public import Resonant.Cluster.Columns
public import Resonant.Cluster.Estimates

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


def spanMap (B : Base N) (f : Fin n → X B) : Frame B n :=
  ∑ j, (EuclideanSpace.proj j : E n →L[ℝ] ℝ).smulRight (f j)

lemma span_apply (f : Fin n → X B) (x : E n) :
    spanMap B f x = ∑ j, x j • f j := by simp [spanMap]

@[simp] lemma span_axis (f : Fin n → X B) (j : Fin n) :
    spanMap B f (axis j) = f j := by rw [span_apply]; simp [axis]

def dual (β : Weight B) (c : ℝ) (T : Frame B n) : X B →L[ℝ] E n := c • Cluster.get β n T

lemma dual_apply (β : Weight B) (c : ℝ) (T : Frame B n) (p : X B) (j : Fin n) :
    dual β c T p j = c * β.mass (T (axis j)) p := by
  simp [dual,Cluster.get_apply]

lemma dual_inner (β : Weight B) (c : ℝ) (T : Frame B n) (p : X B) (x : E n) :
    ⟪x, dual β c T p⟫ = c * β.mass (T x) p := by
  rw [dual,ContinuousLinearMap.smul_apply,real_inner_smul_right,Cluster.adjoint]

lemma dual_cost (β : Weight B) (hc : Cost R false σ) (hf : Cost R δ F) :
    Cost R δ (fun i => dual β (σ i) (F i)) := by
  unfold dual
  have hz := hf.clm (Z := X B →L[ℝ] E n) (Cluster.get β n)
  exact hz.smul hc

lemma vector_cost (hx : ∀ j, Cost R δ (fun i => ξ i j)) : Cost R δ ξ := by
  apply (sum_cost (R := R) (flat := δ) (f := fun i j => ξ i j • axis j)
    Finset.univ (fun j => scalar (hx j) (Cost.const R (axis j)))).congr
  exact Eventually.of_forall fun _ => (split_axis _).symm

lemma gram_cost (hg : ∀ j k, Cost R true (fun i =>
    σ i * β.mass (F i (axis j)) (F i (axis k)) - if j = k then 1 else 0)) :
    Cost R true (fun i => (dual β (σ i) (F i)).comp (F i) - ContinuousLinearMap.id ℝ (E n)) := by
  refine column_cost fun k => vector_cost fun j => (hg j k).congr ?_
  exact Eventually.of_forall fun i => by
    change dual β (σ i) (F i) (F i (axis k)) j - (axis k : E n) j = _
    rw [dual_apply]
    simp [axis,Pi.single_apply,eq_comm]

structure Trial (R : Regime ι) (G : Symmetries B) (β : Weight B) (U : Family N)
    (σ : ι → ℝ) (F : ι → Frame B n) : Prop where
  scale : Cost R false σ
  bounded : Cost R false F
  fixed : ∀ᶠ i in R.l, ∀ x, F i x ∈ G.fixed
  gram : Cost R true (fun i => (dual β (σ i) (F i)).comp (F i) - ContinuousLinearMap.id ℝ (E n))
  residual : ∃ Z : ι → Frame B n, Cost R true Z ∧ ∀ᶠ i in R.l, ∀ x,
    Acts (R.h i) (ref B U (R.h i)) (F i x) (β.density * Z i x)

end Corner.FibreFrame
