module
public import Resonant.Target.Motion

@[expose] public noncomputable section
namespace Corner.Target
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Control Prescription
variable {F G M S : Controls → Line} {I J : Set ℝ} {r u : Controls}
  {C K D a b c x y t ε η ξ δ ν h L q : ℝ} {H : ℕ → ℝ} {z : Code}
  {N i n k j : ℕ} {p : Pulses N} {d : Data N} {Ξ : ℕ → Controls → ScalarChart N}
  {d₀ J₂ pwr γ T₀ : ℝ} {hh : Down p.H}

def skew (M : Controls → Line) (a : ℝ) (r : Controls) (t : ℝ) :=
  deriv (M r) t - deriv (M r) 0 + 2*a^2*t
def adjustedValue (M : Controls → Line) (a : ℝ) (r : Controls) (t : ℝ) :=
  M r t - deriv (M r) 0 * t + a^2*t^2

namespace Motion
variable (hm : Motion I M)
include hm

lemma first_edge : Edge I M (fun r => deriv (M r)) :=
  fun r u hr hu => (hm.smooth r u hr hu).mono fun _ ha _ ht =>
    ((ha _ ht).differentiableAt (by simp)).hasDerivAt

lemma skew_edge (a : ℝ) :
    Edge I (skew M a) (fun r t => iteratedDeriv 2 (M r) t + 2*a^2) := by
  intro r u hr hu
  filter_upwards [hm.smooth r u hr hu] with b hb t ht
  have hd := ((Control.smooth_iterated (hb t ht) 1).differentiableAt (by simp)).hasDerivAt
  rw [iteratedDeriv_succ,iteratedDeriv_one]
  rw [iteratedDeriv_one] at hd
  simpa only [mul_one] using! (hd.sub_const (deriv (M (move r u b)) 0)).add
    ((hasDerivAt_id' t).const_mul (2*a^2))

lemma adjusted_edge (a : ℝ) : Edge I (adjustedValue M a) (skew M a) := by
  intro r u hr hu
  filter_upwards [hm.first_edge r u hr hu] with b hb t ht
  have hi := hasDerivAt_id' t
  have hd := ((hb t ht).sub (hi.const_mul (deriv (M (move r u b)) 0))).add
    ((hi.pow 2).const_mul (a^2))
  refine hd.congr_deriv ?_
  unfold skew
  norm_num
  ring

lemma skew_bound (hi : Convex ℝ I) (h₀ : 0 ∈ I) (hC : 0 < C)
    (hb : ∀ t ∈ I, Bound (fun r => iteratedDeriv 2 (M r) t + 2*a^2) C)
    (ht : t ∈ I) : Bound (fun r => skew M a r t) (2*C*|t|) := by
  have hs : Varies I (skew M a) := (hm.first.offset h₀).shift (fun t => 2*a^2*t)
  have he := (hm.skew_edge a).bound hi (fun _ _ hr hu _ ht => hs.diff hr hu ht)
    (hm.second.shift (fun _ => 2*a^2)) hC hb ht h₀
  simpa only [skew,mul_zero,sub_self,add_zero,sub_zero] using he

lemma adjusted_bound (hi : Convex ℝ I) (h₀ : 0 ∈ I) (hC : 0 < C)
    (hb : ∀ t ∈ I, Bound (fun r => skew M a r t) C)
    (hx : x ∈ I) (hy : y ∈ I) :
    Bound (fun r => adjustedValue M a r x - adjustedValue M a r y) (2*C*|x-y|) := by
  refine (hm.adjusted_edge a).bound hi ?_ ((hm.first.offset h₀).shift (fun t => 2*a^2*t))
    hC hb hx hy
  intro r u hr hu t ht
  exact ((hm.values.diff hr hu ht).sub ((hm.first.diff hr hu h₀).mul_const t)).add_const _

end Motion


end Corner.Target
