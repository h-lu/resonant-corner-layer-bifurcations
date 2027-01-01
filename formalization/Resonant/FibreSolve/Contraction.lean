module
public import Resonant.FibreScale.Choice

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


open Metric
lemma contraction {X : Type} [NormedAddCommGroup X] [CompleteSpace X]
    (L : Set X) (hl : IsClosed L) (hz : (0 : X) ∈ L) (P : E n → X → X)
    (hm : ∀ x ∈ BallZero.disk n, MapsTo (P x) L L)
    (hc : ∀ x ∈ BallZero.disk n, ∀ u ∈ L, ∀ w ∈ L, ‖P x u - P x w‖ ≤ 1/2 * ‖u-w‖)
    (hb : 0 ≤ b)
    (hp : ∀ x ∈ BallZero.disk n, ∀ y ∈ BallZero.disk n, ∀ u ∈ L, ‖P x u - P y u‖ ≤ b * ‖x-y‖) :
    ∃ W : E n → X, ContinuousOn W (BallZero.disk n) ∧
      ∀ x ∈ BallZero.disk n, W x ∈ L ∧ W x = P x (W x) := by
  have ht (x : E n) (hx : x ∈ BallZero.disk n) : ∃ z ∈ L, z = P x z := by
    let q : ℝ≥0 := ⟨1/2,by norm_num⟩
    have hh : ContractingWith q ((hm x hx).restrict (P x) L L) := by
      refine ⟨show (1:ℝ)/2 < 1 from by norm_num,LipschitzWith.of_dist_le_mul fun u w => ?_⟩
      rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
      exact hc x hx _ u.2 _ w.2
    obtain ⟨z,hz',he,_⟩ :=
      ContractingWith.exists_fixedPoint' hl.isComplete (hm x hx) hh hz (edist_ne_top _ _)
    exact ⟨z,hz',he.symm⟩
  choose! W hW he using ht
  refine ⟨W,?_,fun x hx => ⟨hW x hx,he x hx⟩⟩
  suffices LipschitzOnWith (⟨2*b,by positivity⟩ : ℝ≥0) W (BallZero.disk n) from this.continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm]
  have h₁ := hc x hx _ (hW x hx) _ (hW y hy)
  have h₂ := hp x hx y hy _ (hW y hy)
  have h₃ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
  rw [← he x hx,← he y hy] at h₃
  change ‖W x - W y‖ ≤ 2*b * ‖x-y‖
  linarith

end Corner.FibreSolve
