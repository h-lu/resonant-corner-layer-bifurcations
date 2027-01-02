module
public import Resonant.Locality.Decay
public import Resonant.Away.Absorb
public import Resonant.Isolate.Action
public import Resonant.RankOne.Ranges

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


def sample (B : Base N) (u : Field N) : X B :=
  if h : ContinuousOn u B.d.closed then res B h else 0

lemma read_sample (B : Base N) (hu : ContinuousOn u B.d.closed) : Realizes B u (sample B u) := by
  rw [sample,dite_eq_left hu]
  exact fun _ => rfl

lemma sup_sample (B : Base N) (hu : ContinuousOn u B.d.closed) : SupLE B.d u ‖sample B u‖ := by
  intro x hx
  rw [← Real.norm_eq_abs,read_sample B hu ⟨x,hx⟩]
  exact ContinuousMap.norm_coe_le_norm ..

structure Site (v : Normal) (B : Base N) (D : Set (E N)) (U F : Family N)
    (S : Set ℝ) (a : ℝ) : Prop where
  label : Label B.d D
  ref : Reference v B.d D U
  actual : LocalChoice S B.d D U F
  pos : 0 < a
  low : ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Confined B.d D U a c h

def Along (R : Regime ι) (S : Set ℝ) := ∀ᶠ i in R.l, R.h i ∈ S

lemma Along.across {κ : Type} (h : Along R S) (A : ι → Set κ) : Along (RankOne.across R A) S :=
  (RankOne.range_fst R A).eventually h

lemma Site.lower (P : Site v B D U F S a) (hb : 0 < b) (hle : b ≤ a) : Site v B D U F S b := by
  obtain ⟨c,hc,h⟩ := P.low
  exact ⟨P.label,P.ref,P.actual,hb,c,hc,h.mono fun _ hi x hx h' =>
    hi x hx (h'.trans (by linarith))⟩

namespace Site
variable (P : Site v B D U F S a) (hS : Along R S)
include P hS

lemma regular : ∀ᶠ i in R.l, ClassicalField B.d (F (R.h i)) ∧
    ∃ g, Smooth B.d.closed g ∧ Same B.d (F (R.h i)) g := by
  rcases P.actual with rfl|⟨hs,_⟩
  · exact (R.down.eventually (Zoom.smoothN P.ref.1)).mono fun _ hi => ⟨hi.1,_,hi.2,fun _ _ => rfl⟩
  filter_upwards [R.down.eventually hs,hS] with i hi he
  exact ⟨(hi he).1.2.1,Zoom.smooth_solution B.ok (hi he).1⟩

lemma close : Cost R true (fun i => sample B (F (R.h i)) - sample B (U (R.h i))) := by
  rcases P.actual with rfl|⟨_,hs⟩
  · simp only [sub_self]
    exact Cost.zero ..
  intro K
  obtain ⟨C,hC,h⟩ := hs (max K 1) (by positivity)
  have hl : Tendsto (fun i => C*R.h i) R.l (𝓝 0) := by simpa using R.zero.const_mul C
  filter_upwards [R.down.eventually h,hS,P.regular hS,R.down.eventually (Zoom.smoothN P.ref.1),
    R.scale,hl.eventually (Iic_mem_nhds zero_lt_one)] with i hi he h₁ h₂ hp ht
  have hr := (read_sample B (classical_cont h₁.1)).sub (read_sample B (classical_cont h₂.1))
  rw [ContinuousMap.norm_le _ (Real.rpow_nonneg hp.1.le _)]
  intro x
  rw [← hr x,Real.norm_eq_abs]
  refine (hi he _ x.2).trans ?_
  rw [Real.rpow_add_one hp.1.ne',mul_left_comm]
  exact (mul_le_of_le_one_right (Real.rpow_nonneg hp.1.le _) ht).trans
    (Real.rpow_le_rpow_of_exponent_ge hp.1 hp.2 (le_max_left ..))

lemma zclose (K : ℝ) :
    ∀ᶠ i in R.l, SupLE B.d (Z B.d F (R.h i) - Z B.d U (R.h i)) (R.h i ^ K) := by
  filter_upwards [P.regular hS,R.down.eventually (Zoom.smoothN P.ref.1),
    (P.close hS).small (K+1),R.pos] with i h₁ h₂ hi hp x hx
  have hr := (read_sample B (classical_cont h₁.1)).sub (read_sample B (classical_cont h₂.1))
  have hh := hr.strict hi _ hx
  rw [Pi.sub_apply,Real.rpow_add_one hp.ne'] at hh
  rw [Pi.sub_apply,Z,Z,← sub_div,← mul_sub,sub_sub_sub_cancel_right,abs_div,abs_mul,
    abs_of_pos hp,abs_of_pos two_pos,div_le_iff₀ hp]
  linarith [abs_nonneg (F (R.h i) x - U (R.h i) x)]

lemma confined : ∃ c > 0, ∀ᶠ i in R.l, ∀ x ∈ B.d.closed,
    Z B.d F (R.h i) x ≤ 2*a → x ∈ strip B.d D (c*R.h i) := by
  obtain ⟨c,hc,h⟩ := P.low
  refine ⟨c,hc,?_⟩
  filter_upwards [P.zclose hS 1,R.down.eventually h,R.zero.eventually (Iic_mem_nhds P.pos)]
    with i hi he ht x hx hz
  have h' := hi _ hx
  rw [Pi.sub_apply,Real.rpow_one] at h'
  exact he _ hx (by linarith [(abs_le.mp h').1,show R.h i ≤ a from ht,P.pos])

end Site

end Corner.Locality
