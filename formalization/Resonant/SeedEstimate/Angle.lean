module
public import Resonant.SeedEstimate.Band

@[expose] public noncomputable section
namespace Corner.SeedEstimate
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z : E N → Line} {F G T : Family N} {L : ℕ → Line} {W : Coeff N}
open Shell ShellInvariant
open SeedSeries Velocity
variable {D : Built v (0 : Field N) R} {B : Built v (seed N k I χ) U}
  {H : Built v p U}

def share (F : Family N) (h : ℝ) (x : E N) := quadrupole x * F h (‖x‖ • pole N)
def remain (F : Family N) := F - share F

lemma bounded_quad (hN : 2 ≤ N) :
    ∃ c > 0, ∀ x ∈ (shell N).closed, |quadrupole x| ≤ c := by
  have hc : ContinuousOn quadrupole (shell N).closed :=
    fun _ hx => (quad_smooth (closed_ne hx)).continuousAt.continuousWithinAt
  obtain ⟨c,he⟩ := (geometry hN).compact.exists_bound_of_continuousOn hc
  exact ⟨|c|+1,by positivity,fun x hx => (he _ hx).trans (by linarith [le_abs_self c])⟩

lemma Rate.share (hf : Rate K n F) (hN : 2 ≤ N) (hs : K ⊆ (shell N).closed)
    (hp : ∀ x ∈ K, ‖x‖ • pole N ∈ K) : Rate K n (SeedEstimate.share F) := by
  obtain ⟨c,hc,hq⟩ := bounded_quad hN
  have ht : Rate K n (fun h x => F h (‖x‖ • pole N)) := by
    obtain ⟨P,hP,he⟩ := hf
    refine ⟨P,hP,?_⟩
    filter_upwards [he] with h hh x hx
    have hr := hh _ (hp _ hx)
    rwa [fast,rho,coord_norm (by omega)] at hr
  exact ht.bounded (p := quadrupole) (fun x hx => hq x (hs hx)) hc.le

lemma Rate.remain (hf : Rate K n F) (hN : 2 ≤ N) (hs : K ⊆ (shell N).closed)
    (hp : ∀ x ∈ K, ‖x‖ • pole N ∈ K) : Rate K n (SeedEstimate.remain F) :=
  hf.sub (hf.share hN hs hp)

lemma remain_sub (F G : Family N) : remain (F-G) = remain F - remain G := by
  ext h x
  simp only [remain,share,Pi.sub_apply]
  ring

lemma remain_smul (c : ℝ) (F : Family N) : remain (c • F) = c • remain F := by
  ext h x
  simp only [remain,share,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma remain_sum {α : Type} {A : α → Family N} (t : Finset α) :
    remain (∑ i ∈ t, A i) = ∑ i ∈ t, remain (A i) := by
  ext h x
  simp only [remain,share,Pi.sub_apply,Finset.sum_apply,Finset.mul_sum,Finset.sum_sub_distrib]

end Corner.SeedEstimate
