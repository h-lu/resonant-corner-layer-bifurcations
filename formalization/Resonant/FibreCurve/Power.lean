module
public import Resonant.FibreCurve.Symbols

@[expose] public noncomputable section
namespace Corner.FibreCurve
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Strip Band Shear Asymptotics
variable {N : ℕ} {d : Data N} {D : Set (Corner.E N)} {U : Family N} {Y : Coeff N}
  {v : Normal} {M : Cylinder} {P : ℝ → Corner.E N} {G : Strip.Field}
  {z t h x : ℝ} {p : Plane} {q : Point} {k j i n m : ℕ}

namespace Trace
variable (H : Trace v d D U Y M P G)
include H


open Peel (sample Jet)

lemma approx (n : ℕ) :
    ∃ e, Shear.Poly e ∧ ∀ᶠ q in Band.limit, raw d U P M q.h q.p =
      sample (profile M Y P) (n+1) q + q.h^(n+1) * e q := by
  obtain ⟨C,hC,h₁⟩ := H.expansion.2.2.2 n 0 0 0
  let diff := fun q : Point => raw d U P M q.h q.p - sample (profile M Y P) (n+1) q
  refine ⟨fun q => diff q / q.h^(n+1),Shear.dominated
    ((Shear.Poly.const C).mul (Peel.geom H.frame (n+2))) ?_,?_⟩
  · filter_upwards [Band.pos,Band.tend.eventually h₁,fit H.frame] with q hp h₃ hf
    have hi := h₃ _ (H.surf q.p.2) _ hf
    have heq : sample (profile M Y P) (n+1) q =
        2 * ∑ i ∈ Finset.range (n+1), q.h^i * Y i (P q.p.2) (stretch M q) := by
      simp only [sample,profile,stretch,Finset.mul_sum,mul_left_comm (2:ℝ)]
    rw [abs_div,abs_of_pos (pow_pos hp _),div_le_iff₀ (pow_pos hp _)]
    change |raw d U P M q.h q.p - sample (profile M Y P) (n+1) q| ≤ _
    rw [heq,mul_right_comm]
    simpa only [raw,covNorm,cov,iteratedDeriv_zero,logD,Real.exp_zero,mul_one,
      Finset.univ_unique,Finset.sum_singleton,Real.sqrt_sq_eq_abs,jetError,stretch,mul_assoc,one_mul] using hi
  filter_upwards [Band.pos] with q hp
  rw [mul_div_cancel₀ _ (pow_pos hp _).ne']
  unfold diff
  ring

lemma source : Peel.Source (fun q => raw d U P M q.h q.p) (profile M Y P) := by
  refine ⟨H.symbol_profile,fun n => ?_⟩
  cases n with
  | succ n => exact H.approx n
  | zero =>
    obtain ⟨e,he,h⟩ := H.approx 0
    exact ⟨_,(H.symbol_profile 0).poly.add (Shear.Poly.time.mul he),by simpa [sample] using h⟩

lemma term (q : Point) :
    M.a q.p.2 ^ 2 * profile M Y P 0 q.p = 2*v.lower q.p.1 := by
  have hp := H.frame.pos q.p.2
  change M.a q.p.2 ^ 2 * (2 * Y 0 (P q.p.2) (stretch M q)) = _
  rw [H.root]
  field_simp

lemma jets : Jet (fun q => FormSpeed.difference v M q.h q.p) := by
  have hp := Jet.series H.source
  have hA := Jet.core (a := M.a) ⟨H.frame.sm,H.frame.per⟩
  have hg := (Jet.time.mul Jet.time).mul (.slide H.addend)
  apply ((hA.mul hA).mul ((hp.add hg).sub (.fixed (H.symbol_profile 0)))).congr
  filter_upwards with q
  rw [FormSpeed.difference,← H.term q,v_eq H.frame,zz_eq H.frame H.plane,scaled,H.eqn]
  unfold Band.loc
  ring

lemma linear : Shear.Lin (fun q => fV M q.h q.p - Band.main v q) 0
      (fun q => Envelope.potential M q.p.2 q.p.1) := by
  obtain ⟨e,he,h₁⟩ := H.approx 1
  have ha := (a_poly H.frame).pow 2
  refine ⟨((Shear.Poly.const 2).mul ha).mul (first_poly H.model),_,
    ha.mul (he.add (Shear.Poly.shift H.addend)),?_⟩
  filter_upwards [h₁] with q hx
  rw [v_eq H.frame,zz_eq H.frame H.plane,one_mul,scaled,H.eqn,hx,Band.main,
    ← H.term q,Envelope.potential,H.first]
  simp only [sample,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,pow_zero,pow_one,
    zero_add,one_mul,profile,Band.loc]
  ring

end Trace

end Corner.FibreCurve
