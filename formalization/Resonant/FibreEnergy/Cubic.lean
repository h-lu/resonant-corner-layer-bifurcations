module
public import Resonant.FibreEnergy.Bridge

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
set_option linter.concreteInstances false
variable [warp : FibreGauge.Warp]
variable {s : ℝ}
variable {E₀ : Fin n → Packet l} {y₀ : Packet l}
open BandRank (left right)


def coeffs (v : Normal) (M : Fin l → Cylinder) (h : ℝ) (e : Fin n → Packet l) (x : E n)
    (Y : Packet l) : ℕ → ℝ
  | 2 => packetForm v M h (packetSum e x) (packetSum e x) / 2
  | 3 => packetPair (PacketBounds.axial_source M h e x) (packetSum e x) / 3
  | 4 => -packetPair (PacketBounds.axial_source M h e x) Y / 2
  | _ => 0

lemma model_coeff (hy : AxialModelInverseSquare v M h E₀ x y₀) :
    AxialModelCoefficients v M h E₀ x (coeffs v M h E₀ x y₀) :=
  ⟨rfl,rfl,rfl,rfl,_,hy,rfl⟩

lemma Bridge.cubic_small (H : Bridge R v M S K e G U β c₀ J A)
    (hg : StaticRoot.AxialGood R v M (left R K) (right R K) n d) (hx : ∀ᶠ i in R.l, ‖ξ i‖ ≤ 1) :
    Cost R true (fun i => cube β (c₀ (R.h i)) (lifted J e i (ξ i))) := by
  have hf := ball_cost hx
  obtain ⟨_,Y,_,hy⟩ := H.control.axial_inverse H.basis.frame (gap R v M K)
    H.basis.tame (axis_cost hf)
  apply Approx.flat
  apply (H.cubic hf).trans
  apply Approx.zero
  intro L
  filter_upwards [hg (L+1),H.basis.frame,hy,hx,
    RankOne.shrink_bound R (lt_add_one L) 3 zero_lt_one] with i hi he hY hx' hs
  obtain ⟨Φ,_,ht⟩ := hi (e i) he
  have h := (ht (ξ i) hx' _ (model_coeff hY.1)).2.1
  rw [coeffs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)] at h
  rw [Real.norm_eq_abs]
  linarith

omit warp in
lemma uniform_unit {Y : Type} [NormedAddCommGroup Y] (hd : Decides R)
    (f : ι → E n → Y)
    (hs : ∀ x : ι → E n, (∀ᶠ i in R.l, ‖x i‖ ≤ 1) → Cost R true (fun i => f i (x i)))
    (K : ℝ) : ∀ᶠ i in R.l, ∀ x, ‖x‖ ≤ 1 → ‖f i x‖ ≤ R.h i ^ K := by
  by_contra hn
  have h : ∀ᶠ i in R.l, ∃ x, ∃ _ : Unit, ‖x‖ ≤ 1 ∧ R.h i ^ K < ‖f i x‖ := by
    filter_upwards [(hd _).resolve_left hn] with i hi
    push Not at hi
    exact hi.imp fun _ h => ⟨(),h⟩
  obtain ⟨x,_,hx⟩ := ReverseTransfer.select₂ h
  apply hn
  filter_upwards [hx,hs x (hx.mono fun _ hi => hi.1) K] with i hi he
  exact (hi.2.not_ge he).elim

end Corner.FibreEnergy
