module
public import Resonant.Carrier.Phase

@[expose] public noncomputable section
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}


def direction (v : Normal) (M : Cylinder) (x : ℝ) :=
  (avg (betaZero v M) - betaZero v M x)/(2*M.ρ)

structure Locked (v : Normal) (M : Cylinder) (r : ℝ) (U : Line) : Prop where
  smooth : ContDiff ℝ ∞ U
  per : Function.Periodic U period
  lower : Real.sqrt (v.a/2) ≤ r
  deriv_eq : ∀ x, deriv U x = direction v M x / r

lemma locked {H : PhaseFamily} (hp : Real.sqrt (v.a/2) ≤ meridianK M h n)
    (ht : TravelingAt v M L ψ H h n m) :
    Locked v M (meridianK M h n) (H h n m) :=
  ⟨ht.2.1,ht.2.2.1,hp,fun x => by rw [ht.2.2.2.2,direction,div_div]⟩

lemma uniform_line (hr : ContDiff ℝ ∞ F) (hp : Function.Periodic F period) :
    ∃ C > 0, ∀ x, |F x| ≤ C ∧ |deriv F x| ≤ C := by
  obtain ⟨A,hA⟩ := (hp.compact_of_continuous Meridian.positive.ne' hr.continuous).exists_bound_of_continuousOn
    continuousOn_id
  obtain ⟨B,hB⟩ := ((Strip.deriv_periodic hp).compact_of_continuous Meridian.positive.ne'
    (contDiff_infty_iff_deriv.mp hr).2.continuous).exists_bound_of_continuousOn continuousOn_id
  refine ⟨|A|+|B|+1,by positivity,fun x => ?_⟩
  have h₁ : |F x| ≤ A := hA _ (mem_range_self x)
  have h₂ : |deriv F x| ≤ B := hB _ (mem_range_self x)
  constructor <;> linarith [le_abs_self A,le_abs_self B,abs_nonneg A,abs_nonneg B]

lemma phase_bound (hv : Calibrated v) (M : Cylinder) :
    ∃ C > 0, ∀ r U, Locked v M r U → Tone 0 C (phase ∘ U) := by
  have ha := hv.a_pos
  have hc : 0 < Real.sqrt (v.a/2) := by positivity
  by_cases hne : ∃ r U, Locked v M r U
  · obtain ⟨q,G,hG⟩ := hne
    have he : direction v M = fun x => q * deriv G x := by
      funext x
      rw [hG.deriv_eq,mul_div_cancel₀ _ (hc.trans_le hG.lower).ne']
    have hs : ContDiff ℝ ∞ (direction v M) := by
      rw [he]
      exact contDiff_const.mul (contDiff_infty_iff_deriv.mp hG.smooth).2
    have hp : Function.Periodic (direction v M) period := by
      rw [he]
      exact (Strip.deriv_periodic hG.per).comp (q*·)
    obtain ⟨B,hB,hb⟩ := uniform_line hs hp
    let D := B / Real.sqrt (v.a/2)
    have hd : 0 < D := by unfold D; positivity
    refine ⟨1+D+D*D,by positivity,fun r U hU => spin hU.smooth hU.per ?_ ?_⟩
    · intro x
      rw [hU.deriv_eq,abs_div,abs_of_pos (hc.trans_le hU.lower)]
      exact div_le_div₀ hB.le (hb x).1 hc hU.lower
    intro x
    rw [show deriv U = fun y => direction v M y / r from funext hU.deriv_eq,
      deriv_div_const,abs_div,abs_of_pos (hc.trans_le hU.lower)]
    exact div_le_div₀ hB.le (hb x).2 hc hU.lower
  exact ⟨1,one_pos,fun r U h => (hne ⟨r,U,h⟩).elim⟩


end Corner.Carrier
