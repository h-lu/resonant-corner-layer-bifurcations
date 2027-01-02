module
public import Resonant.Ripple.Parts

@[expose] public noncomputable section
namespace Corner.Ripple
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {M : Cylinder} {v : Normal} {L : Levels}
  {u w f g : Wave} {y y' : H} {r s : graph S.A} {a h t b c C : ℝ}
  {i j : Axis} {p : Plane} {z x : ℝ} {G : Axis → Wave} {α β : ℂ}
open Carrier
variable {ι : Type} {F G₀ : ι → Wave} {d e : ι → ℂ} {l : ℝ → ℂ}
variable {q : Window v M} {U V : ℝ → Line} {m : ℕ}
open Envelope
variable {A₀ B₀ : Window v M → Wave}


def limit (v : Normal) (M : Cylinder) : Filter (Window v M) :=
  comap Window.h (𝓝[>] (0:ℝ))

lemma toward : Tendsto Window.h (limit v M) (𝓝[>] (0:ℝ)) := tendsto_comap

lemma tends : Tendsto Window.h (limit v M) (𝓝 (0:ℝ)) :=
  toward.mono_right nhdsWithin_le_nhds

def Second (A : Window v M → Wave) :=
  ∃ C > 0, ∀ᶠ q in limit v M, Flux.Major (A q) (C*q.h^2)

lemma Second.add (ha : Second A₀) (hb : Second B₀) : Second (fun q => A₀ q + B₀ q) := by
  obtain ⟨A,hA,h⟩ := ha
  obtain ⟨B,hB,g⟩ := hb
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [h,g] with q hh hg z x
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans ?_
  rw [mul_add,add_mul]
  exact add_le_add (hh z x) (hg z x)

lemma Second.scale {a₀ : Window v M → ℂ} (hd : Limited a₀) (ha : Second A₀) :
    Second (fun q => a₀ q • A₀ q) := by
  obtain ⟨A,hA,h⟩ := ha
  obtain ⟨D,hD,g⟩ := hd
  refine ⟨D*A,by positivity,?_⟩
  filter_upwards [h] with q hh z x
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul]
  rw [mul_left_comm,mul_assoc D]
  exact mul_le_mul (g q) (hh z x) (by positivity) hD.le

lemma Second.mode (ha : Second A₀) : Second (fun q => q.mode (A₀ q)) := by
  obtain ⟨A,hA,h⟩ := ha
  refine ⟨A,hA,?_⟩
  filter_upwards [h] with q hh z x
  simpa only [Window.mode,Pi.mul_apply,angular,norm_mul,q.unit,mul_one] using hh z x

lemma Second.sum {R : Window v M → Axis → Wave} (h : ∀ j, Second (fun q => R q j)) :
    Second (fun q => ∑ j, R q j) := by
  simp_rw [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

def coef (D : ℝ → Strip.Field) (q : Window v M) (f : Wave) : Wave :=
  fun z x => (D q.h (z,x):ℂ)*f z x

lemma scaled_normalized (he : Shear.Expansion S M i j) (hf : FiniteWaves A₀) :
    Second (fun q => (q.h:ℂ) • coef (Shear.normalized S M i j) q (A₀ q)) := by
  obtain ⟨m,B,hB,h⟩ := he.first
  obtain ⟨C,hC,g⟩ := hf.bound (m+2)
  refine ⟨B*C,by positivity,?_⟩
  filter_upwards [toward.eventually h] with q hh z x
  have ht := hh (z,x)
  have hg := g q z x
  rw [pow_one] at ht
  rw [pow_add] at hg
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,coef,Complex.norm_real,Real.norm_eq_abs,abs_of_pos q.pos]
  have hk := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ q.h*(1+|z|)^2*‖A₀ q z x‖ from mul_nonneg (mul_nonneg q.pos.le (sq_nonneg _)) (norm_nonneg _))
  simp only [Shear.width] at hk
  linarith only [hk,mul_le_mul_of_nonneg_left hg (show 0 ≤ B*q.h^2 by positivity)]


end Corner.Ripple
