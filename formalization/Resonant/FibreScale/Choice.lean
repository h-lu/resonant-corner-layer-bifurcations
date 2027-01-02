module
public import Resonant.FibreScale.Diagonal

@[expose] public noncomputable section
namespace Corner.FibreScale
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


def gram (β : Weight B) (c : ℝ) (T : Frame B n) :=
  (dual β c T).comp T - ContinuousLinearMap.id ℝ (E n)

def residualIn (R : Regime ι) (B : Base N) (β : Weight B) (U : Family N) :=
  fun i => β.square * Away.trace B (residual B.d U (R.h i))

structure Setup (R : Regime ι) (G : Symmetries B) (β : Weight B) (U : Family N)
    (σ : ι → ℝ) (F : ι → Frame B n) (A : ι → Solver G) (d : ℝ) : Prop
    extends FibreInverse.Green R G β U σ F A where
  decides : Decides R
  quartic : FibreEnergy.Comparison R G β σ F A d
  cubic : ∀ {ξ : ι → E n}, (∀ᶠ i in R.l, ‖ξ i‖ ≤ 1) →
    Cost R true (fun i => gradient2 β (σ i) (F i) (ξ i))
  small : Cost R true (residualIn R B β U)
  invariant : ∀ᶠ i in R.l, residualIn R B β U i ∈ G.fixed

structure Chosen (R : Regime ι) (G : Symmetries B) (β : Weight B) (U : Family N)
    (σ : ι → ℝ) (F : ι → Frame B n) (A : ι → Solver G) (d : ℝ)
    (r : ι → ℝ) (Z₀ : ι → Frame B n) (p₀ : ι → X B) : Prop
    extends Setup R G β U σ F A d where
  pos : ∀ᶠ i in R.l, 0 < r i
  flat : Cost R true r
  rhs : Cost R true p₀
  belongs : ∀ᶠ i in R.l, p₀ i ∈ G.fixed
  scale_rhs : ∀ᶠ i in R.l, r i • r i • r i • p₀ i = residualIn R B β U i
  equation : ∀ᶠ i in R.l, ∀ x, Acts (R.h i) (ref B U (R.h i)) (F i x) (β.density * Z₀ i x)
  dividedZ : Cost R true (fun i => (r i)⁻¹ • (r i)⁻¹ • Z₀ i)
  dividedG : Cost R true (fun i => (r i)⁻¹ • (r i)⁻¹ • FibreScale.gram β (σ i) (F i))
  dividedC : ∀ {ξ : ι → E n}, (∀ᶠ i in R.l, ‖ξ i‖ ≤ 1) →
    Cost R true (fun i => (r i)⁻¹ • gradient2 β (σ i) (F i) (ξ i))

theorem Setup.choose (H : Setup R G β U σ F A d) :
    ∃ r Z p, Chosen R G β U σ F A d r Z p := by
  obtain ⟨Z,hz,he⟩ := H.residual
  let P := residualIn R B β U
  let b := fun i (s : ℝ) => s⁻¹ • s⁻¹ • s⁻¹ • P i
  let C := fun i (s : ℝ) =>
    ‖b i s‖ ≤ s ∧ ‖s⁻¹ • s⁻¹ • Z i‖ ≤ s ∧ ‖s⁻¹ • s⁻¹ • FibreScale.gram β (σ i) (F i)‖ ≤ s ∧
      ∀ x, ‖x‖ ≤ 1 → ‖s⁻¹ • gradient2 β (σ i) (F i) x‖ ≤ s
  have hC (K : ℝ) : ∀ᶠ i in R.l, C i (R.h i ^ K) := by
    refine ((divided (divided (divided H.small K) K) K) K).and
      (((divided (divided hz K) K) K).and (((divided (divided H.gram K) K) K).and ?_))
    exact uniform_unit H.decides (fun i x => (R.h i ^ K)⁻¹ • gradient2 β (σ i) (F i) x)
      (fun _ hx => divided (H.cubic hx) K) K
  obtain ⟨r,hr,ht,hc⟩ := diagonal R C hC
  refine ⟨r,Z,fun i => b i (r i),H,hr,ht,dominated ht (hc.mono fun _ h => h.1),?_,?_,he,
    dominated ht (hc.mono fun _ h => h.2.1),dominated ht (hc.mono fun _ h => h.2.2.1),
    fun hx => dominated ht ((hc.and hx).mono fun _ h => h.1.2.2.2 _ h.2)⟩
  · exact H.invariant.mono fun _ hi =>
      G.fixed.smul_mem _ (G.fixed.smul_mem _ (G.fixed.smul_mem _ hi))
  filter_upwards [hr] with i hi
  simp only [b,smul_inv_smul₀ hi.ne',P]

end Corner.FibreScale
