module
public import Resonant.Ripple.Entries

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


lemma rows_second (hv : Calibrated v) (hm : ModelSmooth M) (hc : Corrections v M U V)
    (he : ∀ i j, Shear.Expansion S M i j) (i : Axis) :
    Second (fun q : Window v M =>
      Flux.rowWave S M q.h (q.wave U V) i - (q.h:ℂ) • q.rows i) := by
  simp_rw [Window.difference _ hv hm hc S i]
  exact Second.mode (Second.sum (R := fun q j => q.error S U V i j)
    (fun j => (front_bound hv hm (he i j)).add (scaled_normalized (he i j) (rear_finite hv hm hc j))))

lemma joint {R : Window v M → Axis → Wave} (hr : ∀ i, Second (fun q => R q i)) :
    ∃ C > 0, ∀ᶠ q in limit v M, ∀ i, Flux.Major (R q i) (C*q.h^2) := by
  unfold Second at hr
  choose C hp he using hr
  refine ⟨∑ i, C i,Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty,?_⟩
  filter_upwards [eventually_all.mpr he] with q h i
  exact Flux.major_of_le (h i) (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun j _ => (hp j).le) (Finset.mem_univ i)) (sq_nonneg _))

lemma wave_ok (hv : Calibrated v) (hm : ModelSmooth M) (hc : Corrections v M U V)
    (q : Window v M) : rapidWave (q.wave U V) :=
  q.mode_rapid hc.beta ((amp_finite hv hm hc).rapid q)

theorem trial (hv : Calibrated v) (hm : ModelSmooth M) (hc : Corrections v M U V)
    (hf : Symbolic 2 (Envelope.first M)) (he : ∀ i j, Shear.Expansion S M i j) :
    ∃ C > 0, ∀ᶠ q in limit v M,
      Flux.Trial v M S q.h q.t q.center (C*q.h^2) (q.wave U V) q.rows := by
  obtain ⟨A,hA,ha⟩ := quadratic hv hm hc hf
  obtain ⟨B,hB,hb⟩ := joint (R := fun q i => Flux.rowWave S M q.h (q.wave U V) i -
    (q.h:ℂ) • q.rows i) (rows_second hv hm hc he)
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hb] with q hq
  exact ⟨wave_ok hv hm hc q,fun i => q.mode_rapid hc.beta ((flow_finite hv hm hf i).rapid q),
    Flux.major_of_le (ha q) (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hB.le) (sq_nonneg _)),
    fun i => Flux.major_of_le (hq i) (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hA.le) (sq_nonneg _))⟩


end Corner.Ripple
