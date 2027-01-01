module
public import Resonant.FibreGradient.Bound

@[expose] public noncomputable section
namespace Corner.FibreGradient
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


open Metric

theorem root (H : FibreInverse.Green R G β U σ F A) (hd : Decides R)
    (hp : FibreEnergy.Comparison R G β σ F A d) (g : ι → E n → E n)
    (hc : ∀ᶠ i in R.l, ContinuousOn (g i) (BallZero.disk n))
    (he : ∀ ξ : ι → E n, (∀ᶠ i in R.l, ‖ξ i‖ ≤ 1) →
      Cost R true (fun i => g i (ξ i) - gradient3 G (A i) β (σ i) (F i) (ξ i))) :
    ∀ᶠ i in R.l, ∃ x, ‖x‖ ≤ 1 ∧ g i x = 0 := by
  have hs := uniform_unit hd
    (fun i x => g i x - gradient3 G (A i) β (σ i) (F i) x) he (d+1)
  filter_upwards [H.data,H.inverse,hp (d+1),R.pos,hc,hs,
    RankOne.shrink_bound R (lt_add_one d) 16385 zero_lt_one] with i hi hI ⟨Φ,hΦ,hq⟩ ht hg hf hm
  have hn : ∀ x, ‖x‖ = 1 → ‖g i x - gradient Φ x‖ < ‖gradient Φ x‖ := by
    intro x hx
    have h₁ := bound (quartic hi (A i) (σ i)) hΦ.toFourth (Real.rpow_nonneg ht.le (d+1)) hq hx.le
    rw [gradient_eq hi ht hI] at h₁
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_le_add (hf x hx.le) h₁).trans_lt (lt_of_lt_of_le ?_ (hΦ.lower x hx)))
    linarith
  obtain ⟨x,hx,hx'⟩ := (hΦ.degree.near hg hn).zero
  exact ⟨x,mem_closedBall_zero_iff.mp hx,hx'⟩

end Corner.FibreGradient
