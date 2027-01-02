module
public import Resonant.MeanSpec.Shift

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}
variable (H : Trial R v B S D Λ a δ P F)
include H

def field (B : Base N) (P F : ι → Field N) := fun i => shift B.d (P i) (F i)
def potF (R : Regime ι) (B : Base N) (P F : ι → Field N) :=
  fun i => Z B.d (adjustedField B P F i) (R.h i)
def refZ (R : Regime ι) (B : Base N) (D : Set (E N)) (Λ : Refs N) (P : ι → Field N) :=
  fun i => zR B.d D Λ (P i) (R.h i)
def drift (R : Regime ι) (B : Base N) (D : Set (E N)) (Λ : Refs N) (P : ι → Field N) :=
  fun i => driftR B.d D Λ (P i) (R.h i)

lemma Trial.original :
    ∀ᶠ i in R.l, ClassicalField (B.d.mean (P i)) (F i) ∧
      ∃ g, Smooth B.d.closed g ∧ Same B.d (F i) g := by
  filter_upwards [H.picks,H.chosen,R.down.eventually H.setup.smooth] with i hp hc hr
  rcases hc with he|⟨hs,_⟩
  · rw [he]
    exact ⟨(hr _ hp).1,_,(hr _ hp).2,fun _ _ => rfl⟩
  exact ⟨hs.2.1,Zoom.smooth_solution (d := B.d.mean (P i)) (H.setup.geom hp) hs⟩

lemma Trial.regular :
    ∀ᶠ i in R.l, ClassicalField B.d (field B P F i) ∧
      ∃ g, Smooth B.d.closed g ∧ Same B.d (field B P F i) g := by
  filter_upwards [H.picks,H.original] with i hp hu
  obtain ⟨hc,g,hg,he⟩ := hu
  have hs : Smooth B.d.closed (P i - B.d.p) := fun x hx =>
    (H.setup.pool.1 _ hp _ hx).sub (B.ok.mean_smooth _ hx)
  have ht : ClassicalField B.d (P i - B.d.p) :=
    ⟨fun x hx => (hs x hx).of_le (by simp),H.setup.boundary _ hp⟩
  refine ⟨sub_classical (d := B.d) hc ht,g - (P i - B.d.p),
    fun x hx => (hg _ hx).sub (hs _ hx),?_⟩
  intro x hx
  simp only [field,shift,Pi.sub_apply,he hx]

lemma Trial.read :
    ∀ᶠ i in R.l, Realizes B (field B P F i) (sample B (field B P F i)) :=
  H.regular.mono fun _ hi => read_sample B (classical_cont hi.1)

lemma Trial.zclose : FlatOnSet R (fun _ => B.d.closed) (fun i =>
    potF R B P F i - refZ R B D Λ P i) := by
  intro K
  obtain ⟨C,hC,hb⟩ := H.flat (max K 1 + 1) (by positivity)
  have ht : Tendsto (fun i => 2*C*R.h i) R.l (𝓝 0) := by simpa using R.zero.const_mul (2*C)
  filter_upwards [H.chosen,R.down.eventually hb,R.scale,ht.eventually
    (Iic_mem_nhds zero_lt_one)] with i hi hb hp ht x hx
  have hh := hp.1
  have he : |(F i - baseR B.d D Λ (P i) (R.h i)) x| ≤ R.h i*|δ (R.h i)| := by
    rcases hi with h|⟨_,h⟩
    · rw [h,sub_self,Pi.zero_apply,abs_zero]
      positivity
    exact h _ hx
  have eq : (potF R B P F i - refZ R B D Λ P i) x =
      2 * (F i - baseR B.d D Λ (P i) (R.h i)) x / R.h i := by
    unfold potF adjustedField
    rw [Pi.sub_apply,z_eq,refZ,zR,Z,Pi.sub_apply,
      show (B.d.mean (P i)).p = P i from rfl]
    ring
  rw [eq,abs_div,abs_mul,abs_of_pos two_pos,abs_of_pos hh,div_le_iff₀ hh]
  refine (mul_le_mul_of_nonneg_left he two_pos.le).trans ?_
  rw [mul_left_comm, mul_comm _ (R.h i)]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hb two_pos.le).trans ?_) hh.le
  rw [Real.rpow_add_one hh.ne',← mul_assoc,← mul_assoc,mul_right_comm]
  exact (mul_le_of_le_one_left (by positivity) ht).trans
    (Real.rpow_le_rpow_of_exponent_ge hh hp.2 (le_max_left ..))


end Corner.MeanSpec
