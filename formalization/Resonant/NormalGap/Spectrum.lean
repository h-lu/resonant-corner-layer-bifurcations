module
public import Resonant.NormalGap.Rayleigh

@[expose] public noncomputable section
namespace Corner.NormalGap
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Tangential.LineForm Energy

def Inequality (V φ : Line) (γ M : ℝ) : Prop :=
  ∀ j, LineDomain j → γ * (∫ t, j.val t ^ 2) - M * (∫ t, j.val t * φ t)^2 ≤
    lineForm V j j

lemma of_modes (hV : Matched V) (hp : MemLp φ 2 volume)
    (he : ∀ f, MemLp f 2 volume → ∀ l w, LineMode V l w →
      (γ-l)*(∫ t, f t*w t)^2 ≤ M*(∫ t, f t*φ t)*((∫ t, f t*w t)*(∫ t, w t*φ t))) :
    Inequality V φ γ M := by
  intro j hj
  obtain ⟨B,d,hs⟩ := shift hV
  obtain ⟨x,hx⟩ := represent hs hj
  obtain ⟨s,b,κ,e,hb,hm,_⟩ := basis hs.lower
  let P := hp.toLp φ
  have hP : ⇑P =ᵐ[volume] φ := hp.coeFn_toLp
  rw [pairing hx hx hs,← hx.norm_sq,← real_inner_self_eq_norm_sq,← inner_ae hx.1 hP]
  suffices (γ+d)*⟪J B x,J B x⟫ - M * ⟪J B x,P⟫^2 ≤ ⟪x,x⟫ by linarith
  apply penalized b hb hm
  intro i
  have hn : ‖J B (e i)‖ = 1 := by rw [hb]; exact b.orthonormal.1 _
  have hv := (hm i).mode hn hs.equation
  have hmode : LineMode V (κ i - d) (rep (e i)) := mode_of_transfer hv.1 hv.2
  rw [real_inner_comm (J B x) (b i),← hb,inner_ae hx.1 (rep_ae _),inner_ae hx.1 hP,
    inner_ae (rep_ae _) hP]
  linarith only [he _ hj.1 _ _ hmode]

lemma above (hv : Calibrated v) (h : ∀ l w, LineMode v.upper l w → γ ≤ l) :
    Inequality v.upper v.φ γ 0 := by
  apply of_modes hv.upper hv.mode.mem
  intro f _ l w hw
  rw [zero_mul,zero_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h l w hw)) (sq_nonneg _)

lemma below (hv : Calibrated v) (h : ∀ l w, LineMode v.lower l w → l ≠ -v.a → γ ≤ l) :
    Inequality v.lower v.φ γ (γ+v.a) := by
  apply of_modes hv.lower hv.mode.mem
  intro f _ l w hw
  by_cases hl : l = -v.a
  · subst l
    rcases hv.laws.2.2.2.2.2.2.1 _ hw with rfl|rfl <;>
      simp only [Pi.neg_apply,mul_neg,neg_mul,integral_neg,← sq,hv.mode.2.2.1] <;>
      exact le_of_eq (by ring)
  rw [hw.transfer.orthogonal hv.mode.transfer hv.lower.confines hl,mul_zero,mul_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h l w hw hl)) (sq_nonneg _)

theorem both (hv : Calibrated v) : ∃ γ > 0,
    Inequality v.lower v.φ γ (γ+v.a) ∧ Inequality v.upper v.φ γ 0 := by
  obtain ⟨b,hb,_,hu⟩ := hv.laws.2.2.2.2.2.1
  obtain ⟨c,hc,_,hl⟩ := hv.laws.2.2.2.2.2.2.2
  exact ⟨min c b,lt_min hc hb,below hv (fun l w hw hn =>
    (min_le_left ..).trans (hl l w hw hn)),above hv
      (fun l w hw => (min_le_right ..).trans (hu l w hw))⟩


end Corner.NormalGap
