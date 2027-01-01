module
public import Resonant.FibreSolve.Fixed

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


lemma radii (ha : EndCost R ↥G.fixed A) (hf : Cost R false F) :
    Cost R false (fun i => radius G (A i) (F i)) :=
  (((size_cost ha).mul (norm_cost hf)).add (Cost.const R 1)).mul_left (Cost.const R 2)

lemma eventually_le {f : ι → ℝ} (hf : Cost R true f) (ha : 0 < a) :
    ∀ᶠ i in R.l, f i ≤ a := ((flat_zero hf).eventually (gt_mem_nhds ha)).mono fun _ h => le_of_lt h

lemma allowed (H : FibreScale.Chosen R G β U σ F A d r Z₀ p₀) :
    ∀ᶠ i in R.l, Allowed G β (A i) (F i) (r i) (p₀ i) := by
  have hc := size_cost H.cost
  have h₁ := (H.flat.mul H.flat.bounded).mul_left hc
  have h₂ := (H.flat.mul_left hc).mul (((radii H.cost H.bounded).mul_left
    (Cost.const R 2)).mul_left (Cost.const R ‖β.square‖))
  filter_upwards [H.fixed,H.belongs,H.pos,eventually_le (norm_cost H.rhs) zero_lt_one,
    eventually_le h₁ zero_lt_one,eventually_le h₂ (by norm_num : (0:ℝ) < 1/2)]
    with i hi hp hr hu hc hl
  exact ⟨hi,H.weight,hp,hu,hr,hc,hl⟩

structure Branch (R : Regime ι) (G : Symmetries B) (β : Weight B)
    (A : ι → Solver G) (F : ι → Frame B n) (r : ι → ℝ) (p₀ : ι → X B) (Y : ι → E n → X B) : Prop where
  cont : ∀ᶠ i in R.l, ContinuousOn (Y i) (BallZero.disk n)
  fixed : ∀ᶠ i in R.l, ∀ x, ‖x‖ ≤ 1 → Y i x ∈ ball G (A i) (F i) ∧
    Y i x = step G β (A i) (F i) (r i) (p₀ i) x (Y i x)

lemma branch (H : FibreScale.Chosen R G β U σ F A d r Z₀ p₀) :
    ∃ Y, Branch R G β A F r p₀ Y := by
  obtain ⟨Y,_,hY⟩ := ReverseTransfer.select₂ (P := fun i V (_ : Unit) =>
      ContinuousOn V (BallZero.disk n) ∧ ∀ x, ‖x‖ ≤ 1 → V x ∈ ball G (A i) (F i) ∧
      V x = step G β (A i) (F i) (r i) (p₀ i) x (V x))
    ((allowed H).mono fun _ h => h.fixed.imp fun _ hh => ⟨(),hh⟩)
  exact ⟨Y,hY.mono fun _ h => h.1,hY.mono fun _ h => h.2⟩

end Corner.FibreSolve
