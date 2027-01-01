module
public import Resonant.FibreSolve.Values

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


lemma once {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ι → Y}
    (hr : ∀ᶠ i in R.l, 0 < r i) (ht : Cost R true r)
    (hf : Cost R true (fun i => (r i)⁻¹ • (r i)⁻¹ • f i)) :
    Cost R true (fun i => (r i)⁻¹ • f i) := by
  apply (hf.smul ht.bounded).congr
  filter_upwards [hr] with i hi
  exact (smul_inv_smul₀ hi.ne' _).symm

def correction (β : Weight B) (c s : ℝ) (T Z : Frame B n) (p : X B) (x : E n) :=
  s • p + (s⁻¹ • Z) x + T ((s⁻¹ • gram β c T) x)

lemma correction_flat (H : FibreScale.Chosen R G β U σ F A d r Z₀ p₀)
    (hx : Cost R false ξ) :
    Cost R true (fun i => correction β (σ i) (r i) (F i) (Z₀ i) (p₀ i) (ξ i)) :=
  ((H.rhs.smul H.flat.bounded).add (apply_left (once H.pos H.flat H.dividedZ) hx)).add
    (apply_right H.bounded (apply_left (once H.pos H.flat H.dividedG) hx))

abbrev delta (F : ι → Frame B n) (r : ι → ℝ) (ξ : ι → E n) (W : ι → X B) :=
  fun i => defect (F i) (r i) (ξ i) (W i)

namespace Values
variable (H : FibreScale.Chosen R G β U σ F A d r Z₀ p₀) (C : Values R G β U σ F r p₀ ξ W)
include H C

lemma delta_mem : ∀ᶠ i in R.l, delta F r ξ W i ∈ G.fixed :=
  (H.fixed.and C.fixed).mono fun _ h => defect_mem h.1 h.2 _ _

lemma delta_eq : ∀ᶠ i in R.l, Penal β (R.h i) (σ i) (ref B U (R.h i)) (F i)
    (delta F r ξ W i) (FibreEnergy.source β (W i) +
      correction β (σ i) (r i) (F i) (Z₀ i) (p₀ i) (ξ i)) := by
  filter_upwards [H.pos,H.equation,C.equation] with i hi he hh
  rw [correction,← add_assoc,← add_assoc]
  exact defect_eq hi (he _) hh

lemma delta_cost : Cost R false (delta F r ξ W) :=
  H.toBounds.growth H.decides (delta_mem H C) ((source_cost β C.bounded).add
    (correction_flat H (ball_cost C.unit)).bounded) (delta_eq H C)

lemma close : Approx R W (fun i => F i (ξ i)) := by
  refine ⟨apply_right H.bounded (ball_cost C.unit),?_⟩
  apply ((Cost.zero R true).sub (scalar H.flat (delta_cost H C))).congr
  filter_upwards [H.pos] with i hi
  simp only [delta,defect,smul_inv_smul₀ hi.ne',zero_sub,neg_sub]

end Values

end Corner.FibreSolve
