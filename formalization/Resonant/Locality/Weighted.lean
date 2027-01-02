module
public import Resonant.Locality.Powers
public import Resonant.Locality.Low

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Zoom
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y z : E N} {D Ω : Set (E N)} {U V : Family N}
  {v : Normal} {u w f g : Field N} {A B : Coeff N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {l : Filter ι}


structure Neutral (d : Data N) (f : Field N) : Prop where
  smooth : ContDiff ℝ 2 f
  edge : ∀ x ∈ frontier d.Ω, fderiv ℝ f x = 0

lemma Neutral.power (hf : Neutral d f) (k : ℕ) : Neutral d (f^k) := by
  refine ⟨hf.smooth.pow k,fun x hx => ?_⟩
  induction k with
  | zero =>
    rw [pow_zero,show (1:Field N) = fun _ => 1 from rfl]
    simp
  | succ k ih =>
    have hd := hf.smooth.differentiable (by decide) x
    rw [pow_succ,fderiv_mul (c := f^k) (hd.pow _) hd,hf.edge _ hx,ih]
    simp

lemma Neutral.times (hf : Neutral d f) (hu : ClassicalField d u) : ClassicalField d (f*u) := by
  refine ⟨fun x hx => hf.smooth.contDiffAt.mul (hu.1 _ hx),fun x hx v hv => ?_⟩
  rw [fderiv_mul (hf.smooth.differentiable (by decide) x)
    ((hu.1 _ (frontier_subset_closure hx)).differentiableAt (by decide)),hf.edge _ hx]
  simp [hu.2 x hx v hv]

lemma Neutral.critical (hf : Neutral d f) (hd : Geometry d) (hx : x ∈ d.closed)
    (hm : ∀ y ∈ d.closed, |u y| ≤ |u x|) : cross f u x = 0 := by
  by_cases hi : x ∈ d.Ω
  · have ht : IsLocalExtr u x := by
      rcases le_total (u x) 0 with h|h
      · left
        filter_upwards [hd.isOpen.mem_nhds hi] with y hy
        have he := hm _ (subset_closure hy)
        rw [abs_of_nonpos h] at he
        exact neg_le_neg_iff.mp ((neg_le_abs _).trans he)
      right
      filter_upwards [hd.isOpen.mem_nhds hi] with y hy
      exact (le_abs_self _).trans ((hm _ (subset_closure hy)).trans_eq (abs_of_nonneg h))
    simp [cross,UC.D,ht.fderiv_eq_zero]
  have he := hf.edge x (hd.isOpen.frontier_eq.symm ▸ ⟨hx,hi⟩)
  simp [cross,UC.D,he]

lemma cross_right (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u x) (k : ℕ) :
    f x * cross f (f^k*u) x =
      k*(f x)^k * cross f f x * u x + f x * (f x)^k * cross f u x := by
  simp only [cross,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_dir (f := f^k) (hf.pow _) hu,Pi.pow_apply]
  linear_combination UC.D i f x * u x * pow_dir hf k i

lemma lap_critical (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u x)
    (h : cross f (f^k*u) x = 0) :
    f x^2 * Lap (f^k*u) x =
      f x^2 * f x^k * Lap u x - expense f k x * (f^k*u) x := by
  have hi := hf.differentiableAt (by decide)
  have hc := cross_right hi (hu.differentiableAt (by decide)) k
  rw [h,mul_zero] at hc
  rw [prod_lap (f := f^k) (hf.pow _) hu,Pi.mul_apply,Pi.pow_apply,expense]
  linear_combination u x * pow_lap hf k + 2*f x * pow_cross hi k u - 2*(k:ℝ)*hc

end Corner.Locality
