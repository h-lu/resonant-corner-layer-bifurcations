module
public import Resonant.FibreEnergy.Quartic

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


def Comparison (R : Regime ι) (G : Symmetries B) (β : Weight B)
    (σ : ι → ℝ) (F : ι → Frame B n) (A : ι → Solver G) (d : ℝ) :=
  ∀ L : ℝ, ∀ᶠ i in R.l, ∃ Φ, BallZero.Strong Φ (R.h i ^ d) ∧
    ∀ x : E n, ‖x‖ ≤ 1 → |fourth G (A i) β (σ i) (F i x) - Φ x| ≤ R.h i ^ L

theorem Bridge.uniform (H : Bridge R v M S K e G U β c₀ J A)
    (hg : StaticRoot.AxialGood R v M (left R K) (right R K) n d) :
    Comparison R G β (read R c₀) (lifted J e) A d := by
  intro L
  have h : ∀ᶠ i in R.l, ∃ Φ : E n → ℝ, ∃ _ : Unit,
      BallZero.Strong Φ (R.h i ^ d) ∧ ∀ x : E n, ‖x‖ ≤ 1 →
        ∀ Y, AxialModelInverseSquare v M (R.h i) (e i) x Y →
        |coeffs v M (R.h i) (e i) x Y 4 - Φ x| ≤ R.h i ^ (L+1) := by
    filter_upwards [hg (L+1),H.basis.frame] with i hi he
    obtain ⟨Φ,hΦ,hf⟩ := hi _ he
    exact ⟨Φ,(),hΦ,fun x hx Y hY => (hf x hx _ (model_coeff hY)).2.2⟩
  obtain ⟨Ψ,_,hΨ⟩ := ReverseTransfer.select₂ h
  suffices hr : ∀ᶠ i in R.l, ∀ x : E n, ‖x‖ ≤ 1 →
      |fourth G (A i) β (read R c₀ i) (lifted J e i x) - Ψ i x| ≤ R.h i ^ L from
    (hΨ.and hr).mono fun i hi => ⟨Ψ i,hi.1.1,hi.2⟩
  by_contra hn
  have hb : ∀ᶠ i in R.l, ∃ x : E n, ∃ _ : Unit, ‖x‖ ≤ 1 ∧
      R.h i ^ L < |fourth G (A i) β (read R c₀ i) (lifted J e i x) - Ψ i x| := by
    filter_upwards [(H.decides _).resolve_left hn] with i hi
    push Not at hi
    exact hi.imp fun _ h => ⟨(),h⟩
  obtain ⟨ξ,_,hx⟩ := ReverseTransfer.select₂ hb
  obtain ⟨Y,hy,ha⟩ := H.quartic hg (ξ := ξ) (hx.mono fun _ hi => hi.1)
  apply hn
  filter_upwards [hΨ,hx,hy,ha.diff (L+1),RankOne.shrink_bound R (lt_add_one L) 2 zero_lt_one]
    with i hi hh he hdiff hs
  have he' := hi.2 _ hh.1 _ he
  rw [Real.norm_eq_abs] at hdiff
  have hl := (abs_sub_le _ _ _).trans (add_le_add hdiff he')
  exact (hh.2.not_ge (hl.trans (by linarith))).elim

end Corner.FibreEnergy
