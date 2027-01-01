module
public import Resonant.RingGap.Modes

@[expose] public noncomputable section
namespace Corner.RingGap
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}

lemma Remote.confined (hg : Remote d D h (V h) g) (hh : 0 < h) (hs : 4*h ≤ a)
    (hl : ∀ x ∈ d.closed, Z d V h x ≤ a → x ∈ strip d D (c*h))
    (hx : x ∈ d.closed) (he : Z d (fun _ => g) h x ≤ 2*(a/4)) :
    x ∈ strip d D (c*h) := by
  have hi := (abs_le.mp (hg.size _ hx)).1
  rw [Pi.sub_apply] at hi
  apply hl _ hx
  rw [Z,div_le_iff₀ hh] at he ⊢
  linarith only [mul_le_mul_of_nonneg_right hs hh.le,hi,he]

namespace Packet
variable (M : Packet B R D V L Φ α Ψ) (hV : Reference v B.d D V)
    (hv : Calibrated v) (hl : Label B.d D)
include M hV hv hl

theorem tail : FlatOnSet R (fun i => B.d.closed \ coreTube B.d D (R.h i)) Ψ := by
  obtain ⟨a,ha,c,hc,h⟩ := low_region B.ok hv hl hV
  have hp : 0 < a/4 := by positivity
  intro K
  obtain ⟨n,hn⟩ := times_power (M.modes hV) K
  have ht := (R.rpow M.pos).const_mul ((5:ℝ)/4)
  rw [mul_zero] at ht
  filter_upwards [M.event,R.pos,hn,R.down.eventually h,ht.eventually (Iic_mem_nhds hp),
    R.zero.eventually (Iic_mem_nhds hp),R.down.eventually (exterior B.ok hl hp hc n)]
    with i hi hh he h₀ hb hr ht x hx
  have ha' : 4*R.h i ≤ a := (le_div_iff₀' (by norm_num : (0:ℝ) < 4)).mp hr
  exact (ht (fun _ => Φ i) hi.1.reg (fun _ hx => hi.1.confined hh ha' h₀ hx)
    _ (((le_abs_self _).trans hi.2.1).trans hb) _ hi.2.2 _ (norm_nonneg _)
    (sup_sample B (classical_cont hi.2.2.1)) x hx.1 hx.2).trans he

lemma times {Z : ι → X B} (hz : Cost R false Z)
    (ho : ∀ᶠ i in R.l, ∀ x : B.d.closed, x.val ∈ coreTube B.d D (R.h i) → Z i x = 0) :
    Cost R true (fun i => Z i * sample B (Ψ i)) := by
  intro K
  obtain ⟨C,_,hC⟩ := Variation.Growth.finish hz R.scale
  filter_upwards [M.tail hV hv hl (K+C+1),hC,ho,M.event,R.pos,
    shrink_bound R (lt_add_one K) C one_pos] with i ht hi h₁ he hp hk
  apply (ContinuousMap.norm_le _ (Real.rpow_nonneg hp.le _)).mpr
  intro x
  rw [ContinuousMap.mul_apply,norm_mul]
  by_cases hh : x.val ∈ coreTube B.d D (R.h i)
  · rw [h₁ _ hh,norm_zero,zero_mul]
    exact Real.rpow_nonneg hp.le _
  rw [← read_sample B (classical_cont he.2.2.1) x,Real.norm_eq_abs]
  refine (mul_le_mul (((Z i).norm_coe_le_norm x).trans hi)
    (ht _ ⟨x.2,hh⟩) (abs_nonneg _) ((norm_nonneg _).trans hi)).trans ?_
  rw [mul_assoc,← Real.rpow_add hp,show -C + (K+C+1) = K+1 by ring]
  rw [one_mul] at hk
  exact hk.le

end Packet



lemma Packet.error_cost (M : Packet B R D V L Φ α Ψ) (hV : Reference v B.d D V)
    (hv : Calibrated v) (hl : Label B.d D) :
    Cost R true (fun i => error B (R.h i) (V (R.h i)) (Φ i) (Ψ i)) := by
  have hc : Cost R false (fun i => change B (V (R.h i)) (Φ i)) :=
    Cost.of_le (show Rate R false (fun i => R.h i ^ 2) from by
      simpa using Rate.power R (2:ℝ)) (by
        filter_upwards [regular B hV.1 R,M.event] with i hi hm
        exact hm.1.norm hi)
  apply Cost.smul (M.times hV hv hl (hc.smul (Isolate.inv R)) ?_) (Cost.const R (-2:ℝ))
  filter_upwards [regular B hV.1 R,M.event] with i hi he x hx
  rw [ContinuousMap.smul_apply,← he.1.delta hi x,Pi.sub_apply,he.1.agree hx,sub_self,smul_zero]

theorem defects (R : Regime ι) (hV : Reference v B.d D V) (hv : Calibrated v)
    (hl : Label B.d D) (hL : 0 < L) (K : ℝ) :
    ∀ᶠ i in R.l, ∀ g, Remote B.d D (R.h i) (V (R.h i)) g →
      ∀ b, |b| ≤ 5/4 * R.h i^L → ∀ ψ, Mode B.d (R.h i) g b ψ →
        ‖emb B (error B (R.h i) (V (R.h i)) g ψ)‖ ≤ R.h i^K := by
  let T := fun i => {z : Field N × ℝ × Field N | Remote B.d D (R.h i) (V (R.h i)) z.1 ∧
    |z.2.1| ≤ 5/4 * R.h i^L ∧ Mode B.d (R.h i) z.1 z.2.1 z.2.2}
  have M : Packet B (across R T) D V L (fun z => z.2.1) (fun z => z.2.2.1)
      (fun z => z.2.2.2) := ⟨hL,over_iff.mpr (Eventually.of_forall fun _ _ hz => hz)⟩
  filter_upwards [over_iff.mp (((M.error_cost hV hv hl).clm (emb B)) K)]
    with i hi g hg b hb ψ hm
  exact hi (g,b,ψ) ⟨hg,hb,hm⟩


end Corner.RingGap
